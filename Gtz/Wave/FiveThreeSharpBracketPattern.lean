/-
# Complementary brackets in the sharp `(5,3) <-> (5,2)` duality

For a `(5,3)` design and a sharp rank-two dual, a primal triple and its
complementary sharp pair have vanishing brackets simultaneously.  The proof
is the weighted Naimark bracket law with every positive factor exposed:

* the primal Gram determinant is the squared triple bracket;
* the dual co-Gram determinant is the squared `2 x 2` co-bracket;
* sharp scaling and the invertible sharp whitener multiply that co-bracket by
  a nonzero factor.

This is the missing two-sided dictionary needed to turn the sharp `(2,2,1)`
class partition into the exact dependent-triple pattern upstairs.
-/
import Gtz.Wave.AdjacentSplitObstruction
import Gtz.Wave.ComplementVolumeRowLaw
import Gtz.Wave.SelectionClassRelabel
import Gtz.Wave.StrictPairLeverageFloor
import Gtz.Wave.ShareOneForcing

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 4000000

namespace Gtz

open Matrix

variable {D : WeightedDesign 5 3}

/-- Five pairwise distinct labels split `Fin 5` into a triple and a pair. -/
theorem bijective_sumElim_five {a b c d e : Fin 5}
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hae : a ≠ e)
    (hbc : b ≠ c) (hbd : b ≠ d) (hbe : b ≠ e)
    (hcd : c ≠ d) (hce : c ≠ e) (hde : d ≠ e) :
    Function.Bijective (Sum.elim ![a, b, c] ![d, e]) := by
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨?_, by simp⟩
  intro leftIndex rightIndex hvalue
  cases leftIndex <;> cases rightIndex <;> rename_i leftSlot rightSlot <;>
    fin_cases leftSlot <;> fin_cases rightSlot <;> simp_all

/-- The raw determinant of two co-atoms of a rank-two Naimark dual. -/
def naimarkCoPairBracket (N : NaimarkDual D 2) (left right : Fin 5) : ℝ :=
  N.co left 0 * N.co right 1 - N.co left 1 * N.co right 0

/-- The co-Gram determinant of a pair is its squared raw co-bracket. -/
theorem det_naimarkCoGram_pair (N : NaimarkDual D 2) (left right : Fin 5) :
    (naimarkCoGram N ![left, right]).det
      = naimarkCoPairBracket N left right ^ 2 := by
  simp only [naimarkCoGram, Matrix.det_fin_two, Matrix.of_apply,
    naimarkCoPairBracket, dotProduct, Fin.sum_univ_two,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

/-- The sharp pair bracket is the raw co-bracket times the two positive sharp
scales and the nonzero whitener determinant. -/
theorem pairBracket_naimarkSharpDesign_eq
    (N : NaimarkDual D 2) (F : SharpFrame N) (hm : (2 : ℕ) ≤ 5)
    (left right : Fin 5) :
    pairBracket (naimarkSharpDesign F hm) left right
      = sharpScale D left * sharpScale D right * F.whiten.det
          * naimarkCoPairBracket N left right := by
  simp only [pairBracket, naimarkSharpDesign_atom, naimarkSharpAtom,
    Pi.smul_apply, smul_eq_mul, Matrix.transpose_apply, Matrix.mulVec,
    dotProduct, Fin.sum_univ_two, Matrix.det_fin_two,
    naimarkCoPairBracket]
  ring

/-- Sharp whitening and scaling preserve pair-bracket vanishing, in both
directions. -/
theorem pairBracket_naimarkSharpDesign_eq_zero_iff_co
    (N : NaimarkDual D 2) (F : SharpFrame N) (hm : (2 : ℕ) ≤ 5)
    (left right : Fin 5) :
    pairBracket (naimarkSharpDesign F hm) left right = 0
      ↔ naimarkCoPairBracket N left right = 0 := by
  rw [pairBracket_naimarkSharpDesign_eq N F hm]
  have hleft : sharpScale D left ≠ 0 := (sharpScale_pos D hm left).ne'
  have hright : sharpScale D right ≠ 0 := (sharpScale_pos D hm right).ne'
  have hwhite : F.whiten.det ≠ 0 := F.unit.ne_zero
  constructor
  · intro hzero
    rcases mul_eq_zero.mp hzero with hzero | hzero
    · rcases mul_eq_zero.mp hzero with hzero | hzero
      · rcases mul_eq_zero.mp hzero with hbad | hbad
        · exact absurd hbad hleft
        · exact absurd hbad hright
      · exact absurd hzero hwhite
    · exact hzero
  · intro hzero
    rw [hzero, mul_zero]

/-- The weighted Naimark bracket law gives a two-sided zero dictionary between
a primal triple and the complementary raw co-pair. -/
theorem tripleBracket_eq_zero_iff_naimarkCoPairBracket_eq_zero
    (N : NaimarkDual D 2)
    (x y z left right : Fin 5)
    (hpart : Function.Bijective
      (Sum.elim ![x, y, z] ![left, right])) :
    tripleBracket (D.atom x) (D.atom y) (D.atom z) = 0
      ↔ naimarkCoPairBracket N left right = 0 := by
  have hlaw := naimark_bracket_law N ![x, y, z] ![left, right] hpart
  rw [det_naimarkGram_triple, det_naimarkCoGram_pair] at hlaw
  have htripleWeight : (∏ slot : Fin 3, D.weight (![x, y, z] slot)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun slot _ => (D.weight_pos _).ne'
  have hpairWeight : (∏ slot : Fin 2, D.weight (![left, right] slot)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun slot _ => (D.weight_pos _).ne'
  constructor
  · intro hzero
    rw [hzero] at hlaw
    have hrightZero :
        (∏ slot : Fin 2, D.weight (![left, right] slot))
            * naimarkCoPairBracket N left right ^ 2 = 0 := by
      simpa only [zero_pow (by norm_num : (2 : ℕ) ≠ 0), mul_zero] using hlaw.symm
    have hsq := (mul_eq_zero.mp hrightZero).resolve_left hpairWeight
    rw [pow_two] at hsq
    exact mul_self_eq_zero.mp hsq
  · intro hzero
    rw [hzero] at hlaw
    have hleftZero :
        (∏ slot : Fin 3, D.weight (![x, y, z] slot))
            * tripleBracket (D.atom x) (D.atom y) (D.atom z) ^ 2 = 0 := by
      simpa only [zero_pow (by norm_num : (2 : ℕ) ≠ 0), mul_zero] using hlaw
    have hsq := (mul_eq_zero.mp hleftZero).resolve_left htripleWeight
    rw [pow_two] at hsq
    exact mul_self_eq_zero.mp hsq

/-- **THE COMPLEMENTARY SHARP-BRACKET IFF AT `(5,3)`.** -/
theorem tripleBracket_eq_zero_iff_naimarkSharp_pairBracket_eq_zero
    (N : NaimarkDual D 2) (F : SharpFrame N) (hm : (2 : ℕ) ≤ 5)
    (x y z left right : Fin 5)
    (hpart : Function.Bijective
      (Sum.elim ![x, y, z] ![left, right])) :
    tripleBracket (D.atom x) (D.atom y) (D.atom z) = 0
      ↔ pairBracket (naimarkSharpDesign F hm) left right = 0 := by
  rw [tripleBracket_eq_zero_iff_naimarkCoPairBracket_eq_zero N x y z left right hpart,
    pairBracket_naimarkSharpDesign_eq_zero_iff_co N F hm]

/-! ## The canonical `(2,2,1)` dependent-triple pattern -/

/-- The two dependent shared-line triples and the eight independent triples
of the canonical `(singleton)(pair)(pair)` labeling. -/
structure CanonicalFiveThreeBracketPattern
    (D : WeightedDesign 5 3) (relabel : Equiv.Perm (Fin 5)) : Prop where
  dep012 : tripleBracket (D.atom (relabel 0)) (D.atom (relabel 1))
    (D.atom (relabel 2)) = 0
  dep034 : tripleBracket (D.atom (relabel 0)) (D.atom (relabel 3))
    (D.atom (relabel 4)) = 0
  free013 : tripleBracket (D.atom (relabel 0)) (D.atom (relabel 1))
    (D.atom (relabel 3)) ≠ 0
  free014 : tripleBracket (D.atom (relabel 0)) (D.atom (relabel 1))
    (D.atom (relabel 4)) ≠ 0
  free023 : tripleBracket (D.atom (relabel 0)) (D.atom (relabel 2))
    (D.atom (relabel 3)) ≠ 0
  free024 : tripleBracket (D.atom (relabel 0)) (D.atom (relabel 2))
    (D.atom (relabel 4)) ≠ 0
  free123 : tripleBracket (D.atom (relabel 1)) (D.atom (relabel 2))
    (D.atom (relabel 3)) ≠ 0
  free124 : tripleBracket (D.atom (relabel 1)) (D.atom (relabel 2))
    (D.atom (relabel 4)) ≠ 0
  free134 : tripleBracket (D.atom (relabel 1)) (D.atom (relabel 3))
    (D.atom (relabel 4)) ≠ 0
  free234 : tripleBracket (D.atom (relabel 2)) (D.atom (relabel 3))
    (D.atom (relabel 4)) ≠ 0

/-- **THE SHARP `(2,2,1)` CLASSES GIVE EXACTLY THE DIAMOND BRACKET
PATTERN UPSTAIRS.** -/
theorem canonicalFiveThreeBracketPattern_of_sharpClasses
    (D : WeightedDesign 5 3) (htie : IsTie D)
    (N : NaimarkDual D 2) (F : SharpFrame N) (hm : (2 : ℕ) ≤ 5)
    (relabel : Equiv.Perm (Fin 5))
    (halpha : tieClass (naimarkSharpDesign F hm) (relabel 0) = {relabel 0})
    (hbeta1 : tieClass (naimarkSharpDesign F hm) (relabel 1)
      = {relabel 1, relabel 2})
    (hbeta2 : tieClass (naimarkSharpDesign F hm) (relabel 2)
      = {relabel 1, relabel 2})
    (hgamma3 : tieClass (naimarkSharpDesign F hm) (relabel 3)
      = {relabel 3, relabel 4}) :
    CanonicalFiveThreeBracketPattern D relabel := by
  let sharp := naimarkSharpDesign F hm
  have htieSharp : IsTie sharp := isTie_naimarkSharpDesign_of_isTie F hm htie
  have hheavy := heavy_of_isTie sharp htieSharp
  have hnostrict := noStrictPair_of_isTie sharp htieSharp
  have hpairClass (left right : Fin 5) :
      pairBracket sharp left right = 0 ↔ right ∈ tieClass sharp left := by
    have hcriterion :=
      (mem_tieClass_iff_planeWedge_eq_zero sharp hheavy hnostrict left right).symm
    simpa only [pairBracket, planeWedge] using hcriterion
  have h12 : pairBracket sharp (relabel 1) (relabel 2) = 0 := by
    rw [hpairClass, hbeta1]
    simp
  have h34 : pairBracket sharp (relabel 3) (relabel 4) = 0 := by
    rw [hpairClass, hgamma3]
    simp
  have h24 : pairBracket sharp (relabel 2) (relabel 4) ≠ 0 := by
    intro hzero
    have hmem := (hpairClass (relabel 2) (relabel 4)).mp hzero
    rw [hbeta2] at hmem
    simpa using hmem
  have h23 : pairBracket sharp (relabel 2) (relabel 3) ≠ 0 := by
    intro hzero
    have hmem := (hpairClass (relabel 2) (relabel 3)).mp hzero
    rw [hbeta2] at hmem
    simpa using hmem
  have h14 : pairBracket sharp (relabel 1) (relabel 4) ≠ 0 := by
    intro hzero
    have hmem := (hpairClass (relabel 1) (relabel 4)).mp hzero
    rw [hbeta1] at hmem
    simpa using hmem
  have h13 : pairBracket sharp (relabel 1) (relabel 3) ≠ 0 := by
    intro hzero
    have hmem := (hpairClass (relabel 1) (relabel 3)).mp hzero
    rw [hbeta1] at hmem
    simpa using hmem
  have h04 : pairBracket sharp (relabel 0) (relabel 4) ≠ 0 := by
    intro hzero
    have hmem := (hpairClass (relabel 0) (relabel 4)).mp hzero
    rw [halpha] at hmem
    simpa using hmem
  have h03 : pairBracket sharp (relabel 0) (relabel 3) ≠ 0 := by
    intro hzero
    have hmem := (hpairClass (relabel 0) (relabel 3)).mp hzero
    rw [halpha] at hmem
    simpa using hmem
  have h02 : pairBracket sharp (relabel 0) (relabel 2) ≠ 0 := by
    intro hzero
    have hmem := (hpairClass (relabel 0) (relabel 2)).mp hzero
    rw [halpha] at hmem
    simpa using hmem
  have h01 : pairBracket sharp (relabel 0) (relabel 1) ≠ 0 := by
    intro hzero
    have hmem := (hpairClass (relabel 0) (relabel 1)).mp hzero
    rw [halpha] at hmem
    simpa using hmem
  have hne {i j : Fin 5} (hij : i ≠ j) : relabel i ≠ relabel j :=
    relabel.injective.ne hij
  have hpart01234 : Function.Bijective
      (Sum.elim ![relabel 0, relabel 1, relabel 2] ![relabel 3, relabel 4]) :=
    bijective_sumElim_five (hne (by decide)) (hne (by decide))
      (hne (by decide)) (hne (by decide)) (hne (by decide))
      (hne (by decide)) (hne (by decide)) (hne (by decide))
      (hne (by decide)) (hne (by decide))
  have hpart03412 : Function.Bijective
      (Sum.elim ![relabel 0, relabel 3, relabel 4] ![relabel 1, relabel 2]) :=
    bijective_sumElim_five (hne (by decide)) (hne (by decide))
      (hne (by decide)) (hne (by decide)) (hne (by decide))
      (hne (by decide)) (hne (by decide)) (hne (by decide))
      (hne (by decide)) (hne (by decide))
  have hpart01324 : Function.Bijective
      (Sum.elim ![relabel 0, relabel 1, relabel 3] ![relabel 2, relabel 4]) :=
    bijective_sumElim_five (hne (by decide)) (hne (by decide))
      (hne (by decide)) (hne (by decide)) (hne (by decide))
      (hne (by decide)) (hne (by decide)) (hne (by decide))
      (hne (by decide)) (hne (by decide))
  have hpart01423 : Function.Bijective
      (Sum.elim ![relabel 0, relabel 1, relabel 4] ![relabel 2, relabel 3]) :=
    bijective_sumElim_five (hne (by decide)) (hne (by decide))
      (hne (by decide)) (hne (by decide)) (hne (by decide))
      (hne (by decide)) (hne (by decide)) (hne (by decide))
      (hne (by decide)) (hne (by decide))
  have hpart02314 : Function.Bijective
      (Sum.elim ![relabel 0, relabel 2, relabel 3] ![relabel 1, relabel 4]) :=
    bijective_sumElim_five (hne (by decide)) (hne (by decide))
      (hne (by decide)) (hne (by decide)) (hne (by decide))
      (hne (by decide)) (hne (by decide)) (hne (by decide))
      (hne (by decide)) (hne (by decide))
  have hpart02413 : Function.Bijective
      (Sum.elim ![relabel 0, relabel 2, relabel 4] ![relabel 1, relabel 3]) :=
    bijective_sumElim_five (hne (by decide)) (hne (by decide))
      (hne (by decide)) (hne (by decide)) (hne (by decide))
      (hne (by decide)) (hne (by decide)) (hne (by decide))
      (hne (by decide)) (hne (by decide))
  have hpart12304 : Function.Bijective
      (Sum.elim ![relabel 1, relabel 2, relabel 3] ![relabel 0, relabel 4]) :=
    bijective_sumElim_five (hne (by decide)) (hne (by decide))
      (hne (by decide)) (hne (by decide)) (hne (by decide))
      (hne (by decide)) (hne (by decide)) (hne (by decide))
      (hne (by decide)) (hne (by decide))
  have hpart12403 : Function.Bijective
      (Sum.elim ![relabel 1, relabel 2, relabel 4] ![relabel 0, relabel 3]) :=
    bijective_sumElim_five (hne (by decide)) (hne (by decide))
      (hne (by decide)) (hne (by decide)) (hne (by decide))
      (hne (by decide)) (hne (by decide)) (hne (by decide))
      (hne (by decide)) (hne (by decide))
  have hpart13402 : Function.Bijective
      (Sum.elim ![relabel 1, relabel 3, relabel 4] ![relabel 0, relabel 2]) :=
    bijective_sumElim_five (hne (by decide)) (hne (by decide))
      (hne (by decide)) (hne (by decide)) (hne (by decide))
      (hne (by decide)) (hne (by decide)) (hne (by decide))
      (hne (by decide)) (hne (by decide))
  have hpart23401 : Function.Bijective
      (Sum.elim ![relabel 2, relabel 3, relabel 4] ![relabel 0, relabel 1]) :=
    bijective_sumElim_five (hne (by decide)) (hne (by decide))
      (hne (by decide)) (hne (by decide)) (hne (by decide))
      (hne (by decide)) (hne (by decide)) (hne (by decide))
      (hne (by decide)) (hne (by decide))
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (tripleBracket_eq_zero_iff_naimarkSharp_pairBracket_eq_zero
      N F hm _ _ _ _ _ hpart01234).mpr h34
  · exact (tripleBracket_eq_zero_iff_naimarkSharp_pairBracket_eq_zero
      N F hm _ _ _ _ _ hpart03412).mpr h12
  · exact fun hzero => h24
      ((tripleBracket_eq_zero_iff_naimarkSharp_pairBracket_eq_zero
        N F hm _ _ _ _ _ hpart01324).mp hzero)
  · exact fun hzero => h23
      ((tripleBracket_eq_zero_iff_naimarkSharp_pairBracket_eq_zero
        N F hm _ _ _ _ _ hpart01423).mp hzero)
  · exact fun hzero => h14
      ((tripleBracket_eq_zero_iff_naimarkSharp_pairBracket_eq_zero
        N F hm _ _ _ _ _ hpart02314).mp hzero)
  · exact fun hzero => h13
      ((tripleBracket_eq_zero_iff_naimarkSharp_pairBracket_eq_zero
        N F hm _ _ _ _ _ hpart02413).mp hzero)
  · exact fun hzero => h04
      ((tripleBracket_eq_zero_iff_naimarkSharp_pairBracket_eq_zero
        N F hm _ _ _ _ _ hpart12304).mp hzero)
  · exact fun hzero => h03
      ((tripleBracket_eq_zero_iff_naimarkSharp_pairBracket_eq_zero
        N F hm _ _ _ _ _ hpart12403).mp hzero)
  · exact fun hzero => h02
      ((tripleBracket_eq_zero_iff_naimarkSharp_pairBracket_eq_zero
        N F hm _ _ _ _ _ hpart13402).mp hzero)
  · exact fun hzero => h01
      ((tripleBracket_eq_zero_iff_naimarkSharp_pairBracket_eq_zero
        N F hm _ _ _ _ _ hpart23401).mp hzero)

/-- **EVERY PRIMITIVE `(5,3)` TIE HAS THE CANONICAL DIAMOND BRACKET
PATTERN.**  The sharp rank-two classification supplies the `(2,2,1)` class
permutation; the complementary bracket iff transports it upstairs. -/
theorem exists_canonicalFiveThreeBracketPattern
    (D : WeightedDesign 5 3) (htie : IsTie D)
    (hprimitive : IsPrimitiveDesign D) :
    ∃ relabel : Equiv.Perm (Fin 5), CanonicalFiveThreeBracketPattern D relabel := by
  obtain ⟨N⟩ : Nonempty (NaimarkDual D 2) := exists_naimarkDual D (by norm_num)
  obtain ⟨F⟩ := exists_sharpFrame N (by norm_num)
  obtain ⟨relabel, halpha, hbeta1, hbeta2, hgamma3, _hgamma4⟩ :=
    exists_two_two_one_tieClassPermutation_naimarkSharp
      D htie hprimitive N F (by norm_num)
  exact ⟨relabel, canonicalFiveThreeBracketPattern_of_sharpClasses
    D htie N F (by norm_num) relabel halpha hbeta1 hbeta2 hgamma3⟩

/-! ## Every label has two transverse adjacent nulls -/

/-- **THE FULL `(5,3)` SPLIT OBSTRUCTION, AT EVERY LABEL.**  Every atom of a
primitive `(5,3)` tie lies in two adjacent weak dominators whose null vectors
span transversely to that atom.

For the four nonshared labels, one of the two shared-line triples kills the
`(a.e)` summand and strict pair minors make `ell_e-1` nonzero.  For the shared
label, `atomShare < 1` chooses at least one nonorthogonal partner; the other
shared-line triple kills the excess summand, leaving the nonzero pairing.
-/
theorem exists_twoNull_splitObstruction_at_atom_fiveThree
    (D : WeightedDesign 5 3) (htie : IsTie D)
    (hprimitive : IsPrimitiveDesign D) (target : Fin 5) :
    ∃ a x y : Fin 5, ∃ u v : Fin 3 → ℝ,
      a ≠ target ∧ a ≠ x ∧ a ≠ y
        ∧ target ≠ x ∧ target ≠ y ∧ x ≠ y
        ∧ Dominates D {a, target, x} ∧ Dominates D {a, target, y}
        ∧ (subsetSum D {a, target, x} - 1) *ᵥ u = 0
        ∧ (subsetSum D {a, target, y} - 1) *ᵥ v = 0
        ∧ tripleBracket (D.atom target) u v ≠ 0 := by
  obtain ⟨relabel, pattern⟩ :=
    exists_canonicalFiveThreeBracketPattern D htie hprimitive
  have hne {i j : Fin 5} (hij : i ≠ j) : relabel i ≠ relabel j :=
    relabel.injective.ne hij
  have hswapZero {first second third : Fin 3 → ℝ}
      (hzero : tripleBracket first second third = 0) :
      tripleBracket first third second = 0 := by
    rw [tripleBracket_swapRight, hzero, neg_zero]
  have hswapNe {first second third : Fin 3 → ℝ}
      (hneBracket : tripleBracket first second third ≠ 0) :
      tripleBracket first third second ≠ 0 := by
    intro hzero
    exact hneBracket (by rw [tripleBracket_swapRight, hzero, neg_zero])
  have hcycleNe {first second third : Fin 3 → ℝ}
      (hneBracket : tripleBracket first second third ≠ 0) :
      tripleBracket third first second ≠ 0 := by
    intro hzero
    apply hneBracket
    calc
      tripleBracket first second third = tripleBracket second third first :=
        (tripleBracket_cycle first second third).symm
      _ = tripleBracket third first second :=
        (tripleBracket_cycle second third first).symm
      _ = 0 := hzero
  have hdom013 : Dominates D {relabel 0, relabel 1, relabel 3} :=
    supportLawFiveThree_holds D htie hprimitive _ _ _
      (hne (by decide)) (hne (by decide)) (hne (by decide)) pattern.free013
  have hdom014 : Dominates D {relabel 0, relabel 1, relabel 4} :=
    supportLawFiveThree_holds D htie hprimitive _ _ _
      (hne (by decide)) (hne (by decide)) (hne (by decide)) pattern.free014
  have hdom023 : Dominates D {relabel 0, relabel 2, relabel 3} :=
    supportLawFiveThree_holds D htie hprimitive _ _ _
      (hne (by decide)) (hne (by decide)) (hne (by decide)) pattern.free023
  have hdom024 : Dominates D {relabel 0, relabel 2, relabel 4} :=
    supportLawFiveThree_holds D htie hprimitive _ _ _
      (hne (by decide)) (hne (by decide)) (hne (by decide)) pattern.free024
  have hdom123 : Dominates D {relabel 1, relabel 2, relabel 3} :=
    supportLawFiveThree_holds D htie hprimitive _ _ _
      (hne (by decide)) (hne (by decide)) (hne (by decide)) pattern.free123
  have hdom124 : Dominates D {relabel 1, relabel 2, relabel 4} :=
    supportLawFiveThree_holds D htie hprimitive _ _ _
      (hne (by decide)) (hne (by decide)) (hne (by decide)) pattern.free124
  have hdom134 : Dominates D {relabel 1, relabel 3, relabel 4} :=
    supportLawFiveThree_holds D htie hprimitive _ _ _
      (hne (by decide)) (hne (by decide)) (hne (by decide)) pattern.free134
  have hdom234 : Dominates D {relabel 2, relabel 3, relabel 4} :=
    supportLawFiveThree_holds D htie hprimitive _ _ _
      (hne (by decide)) (hne (by decide)) (hne (by decide)) pattern.free234
  have hdomReorder {i j k p q r : Fin 5}
      (hdom : Dominates D {i, j, k})
      (hset : ({i, j, k} : Finset (Fin 5)) = {p, q, r}) :
      Dominates D {p, q, r} := by
    rw [← hset]
    exact hdom
  have hdom103 : Dominates D {relabel 1, relabel 0, relabel 3} :=
    hdomReorder hdom013 (by ext; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto)
  have hdom104 : Dominates D {relabel 1, relabel 0, relabel 4} :=
    hdomReorder hdom014 (by ext; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto)
  have hdom203 : Dominates D {relabel 2, relabel 0, relabel 3} :=
    hdomReorder hdom023 (by ext; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto)
  have hdom204 : Dominates D {relabel 2, relabel 0, relabel 4} :=
    hdomReorder hdom024 (by ext; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto)
  have hdom302 : Dominates D {relabel 3, relabel 0, relabel 2} :=
    hdomReorder hdom023 (by ext; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto)
  have hdom301 : Dominates D {relabel 3, relabel 0, relabel 1} :=
    hdomReorder hdom013 (by ext; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto)
  have hdom402 : Dominates D {relabel 4, relabel 0, relabel 2} :=
    hdomReorder hdom024 (by ext; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto)
  have hdom401 : Dominates D {relabel 4, relabel 0, relabel 1} :=
    hdomReorder hdom014 (by ext; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto)
  have hdom032 : Dominates D {relabel 0, relabel 3, relabel 2} :=
    hdomReorder hdom023 (by ext; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto)
  have hdom031 : Dominates D {relabel 0, relabel 3, relabel 1} :=
    hdomReorder hdom013 (by ext; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto)
  have hdom042 : Dominates D {relabel 0, relabel 4, relabel 2} :=
    hdomReorder hdom024 (by ext; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto)
  have hdom041 : Dominates D {relabel 0, relabel 4, relabel 1} :=
    hdomReorder hdom014 (by ext; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto)
  have hexcess (label : Fin 5) : leverageOf (D.atom label) - 1 ≠ 0 := by
    have hraw := two_add_weight_lt_leverage_mul_of_strictPairs D (by norm_num)
      label (fun other hother =>
        pairGapMinor_pos_of_isTie_fiveThree D htie hprimitive (Ne.symm hother))
    have hweightLt := weight_lt_one D (by norm_num) label
    have hlev : 1 < leverageOf (D.atom label) := by
      by_contra hnot
      push Not at hnot
      have hfactor : 0 ≤ 1 + 2 * D.weight label := by
        nlinarith [D.weight_pos label]
      have hupper := mul_le_mul_of_nonneg_right hnot hfactor
      nlinarith
    exact sub_ne_zero.mpr (ne_of_gt hlev)
  obtain ⟨targetSlot, rfl⟩ := relabel.surjective target
  fin_cases targetSlot
  · have hlevPos : 0 < leverageOf (D.atom (relabel 0)) := by
      rw [leverageOf_eq_dotProduct]
      exact dotProduct_self_pos
        (atom_ne_zero_of_isPrimitiveDesign (by norm_num) D hprimitive (relabel 0))
    have hshareLt := share_lt_one_of_isTie (by norm_num) D htie (relabel 0)
    have hpartner : ∃ partner : Fin 5, partner ≠ relabel 0
        ∧ D.atom partner ⬝ᵥ D.atom (relabel 0) ≠ 0 := by
      by_contra hnone
      have horth : ∀ partner : Fin 5, partner ≠ relabel 0 →
          D.atom partner ⬝ᵥ D.atom (relabel 0) = 0 := by
        intro partner hpartner
        by_contra hdot
        exact hnone ⟨partner, hpartner, hdot⟩
      have hshareEq :=
        (atomShare_eq_one_iff_forall_dotProduct_eq_zero
          D (relabel 0) hlevPos).mpr horth
      change D.weight (relabel 0) * leverageOf (D.atom (relabel 0)) = 1 at hshareEq
      linarith
    obtain ⟨partner, hpartnerZero, hpairing⟩ := hpartner
    obtain ⟨partnerSlot, rfl⟩ := relabel.surjective partner
    fin_cases partnerSlot
    · exact absurd rfl hpartnerZero
    · obtain ⟨u, v, hu, hv, huv⟩ :=
        exists_adjacentDominator_twoNull_splitObstruction_fiveThree
          D htie (a := relabel 1) (e := relabel 0)
          (x := relabel 3) (y := relabel 4)
          (hne (by decide)) (hne (by decide)) (hne (by decide))
          (hne (by decide)) (hne (by decide)) (hne (by decide))
          hdom103 hdom104
          (Or.inl ⟨hswapZero pattern.dep034, hpairing,
            hswapNe pattern.free134⟩)
      exact ⟨relabel 1, relabel 3, relabel 4, u, v,
        hne (by decide), hne (by decide), hne (by decide),
        hne (by decide), hne (by decide), hne (by decide),
        hdom103, hdom104, hu, hv, huv⟩
    · obtain ⟨u, v, hu, hv, huv⟩ :=
        exists_adjacentDominator_twoNull_splitObstruction_fiveThree
          D htie (a := relabel 2) (e := relabel 0)
          (x := relabel 3) (y := relabel 4)
          (hne (by decide)) (hne (by decide)) (hne (by decide))
          (hne (by decide)) (hne (by decide)) (hne (by decide))
          hdom203 hdom204
          (Or.inl ⟨hswapZero pattern.dep034, hpairing,
            hswapNe pattern.free234⟩)
      exact ⟨relabel 2, relabel 3, relabel 4, u, v,
        hne (by decide), hne (by decide), hne (by decide),
        hne (by decide), hne (by decide), hne (by decide),
        hdom203, hdom204, hu, hv, huv⟩
    · obtain ⟨u, v, hu, hv, huv⟩ :=
        exists_adjacentDominator_twoNull_splitObstruction_fiveThree
          D htie (a := relabel 3) (e := relabel 0)
          (x := relabel 2) (y := relabel 1)
          (hne (by decide)) (hne (by decide)) (hne (by decide))
          (hne (by decide)) (hne (by decide)) (hne (by decide))
          hdom302 hdom301
          (Or.inl ⟨pattern.dep012, hpairing,
            hcycleNe pattern.free123⟩)
      exact ⟨relabel 3, relabel 2, relabel 1, u, v,
        hne (by decide), hne (by decide), hne (by decide),
        hne (by decide), hne (by decide), hne (by decide),
        hdom302, hdom301, hu, hv, huv⟩
    · obtain ⟨u, v, hu, hv, huv⟩ :=
        exists_adjacentDominator_twoNull_splitObstruction_fiveThree
          D htie (a := relabel 4) (e := relabel 0)
          (x := relabel 2) (y := relabel 1)
          (hne (by decide)) (hne (by decide)) (hne (by decide))
          (hne (by decide)) (hne (by decide)) (hne (by decide))
          hdom402 hdom401
          (Or.inl ⟨pattern.dep012, hpairing,
            hcycleNe pattern.free124⟩)
      exact ⟨relabel 4, relabel 2, relabel 1, u, v,
        hne (by decide), hne (by decide), hne (by decide),
        hne (by decide), hne (by decide), hne (by decide),
        hdom402, hdom401, hu, hv, huv⟩
  · obtain ⟨u, v, hu, hv, huv⟩ :=
      exists_adjacentDominator_twoNull_splitObstruction_fiveThree
        D htie (a := relabel 0) (e := relabel 1)
        (x := relabel 3) (y := relabel 4)
        (hne (by decide)) (hne (by decide)) (hne (by decide))
        (hne (by decide)) (hne (by decide)) (hne (by decide))
        hdom013 hdom014
        (Or.inr ⟨hswapZero pattern.dep034, hexcess (relabel 1),
          hswapNe pattern.free134⟩)
    exact ⟨relabel 0, relabel 3, relabel 4, u, v,
      hne (by decide), hne (by decide), hne (by decide),
      hne (by decide), hne (by decide), hne (by decide),
      hdom013, hdom014, hu, hv, huv⟩
  · obtain ⟨u, v, hu, hv, huv⟩ :=
      exists_adjacentDominator_twoNull_splitObstruction_fiveThree
        D htie (a := relabel 0) (e := relabel 2)
        (x := relabel 3) (y := relabel 4)
        (hne (by decide)) (hne (by decide)) (hne (by decide))
        (hne (by decide)) (hne (by decide)) (hne (by decide))
        hdom023 hdom024
        (Or.inr ⟨hswapZero pattern.dep034, hexcess (relabel 2),
          hswapNe pattern.free234⟩)
    exact ⟨relabel 0, relabel 3, relabel 4, u, v,
      hne (by decide), hne (by decide), hne (by decide),
      hne (by decide), hne (by decide), hne (by decide),
      hdom023, hdom024, hu, hv, huv⟩
  · obtain ⟨u, v, hu, hv, huv⟩ :=
      exists_adjacentDominator_twoNull_splitObstruction_fiveThree
        D htie (a := relabel 0) (e := relabel 3)
        (x := relabel 2) (y := relabel 1)
        (hne (by decide)) (hne (by decide)) (hne (by decide))
        (hne (by decide)) (hne (by decide)) (hne (by decide))
        hdom032 hdom031
        (Or.inr ⟨pattern.dep012, hexcess (relabel 3),
          hcycleNe pattern.free123⟩)
    exact ⟨relabel 0, relabel 2, relabel 1, u, v,
      hne (by decide), hne (by decide), hne (by decide),
      hne (by decide), hne (by decide), hne (by decide),
      hdom032, hdom031, hu, hv, huv⟩
  · obtain ⟨u, v, hu, hv, huv⟩ :=
      exists_adjacentDominator_twoNull_splitObstruction_fiveThree
        D htie (a := relabel 0) (e := relabel 4)
        (x := relabel 2) (y := relabel 1)
        (hne (by decide)) (hne (by decide)) (hne (by decide))
        (hne (by decide)) (hne (by decide)) (hne (by decide))
        hdom042 hdom041
        (Or.inr ⟨pattern.dep012, hexcess (relabel 4),
          hcycleNe pattern.free124⟩)
    exact ⟨relabel 0, relabel 2, relabel 1, u, v,
      hne (by decide), hne (by decide), hne (by decide),
      hne (by decide), hne (by decide), hne (by decide),
      hdom042, hdom041, hu, hv, huv⟩

end Gtz
