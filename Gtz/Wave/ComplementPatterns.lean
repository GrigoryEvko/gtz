/-
# The complement forms of the pattern lemmas of the crux ladder

## What this module does

Each pattern lemma of the crux ladder gives `False` from a configuration of triples in the
argmax family of a crux.  The level flip `Gtz.levelFlipCrux` gives a second crux.  The argmax
family of the second crux is the family of the complements of the argmax triples
(`Gtz.chartArgmaxFamily_levelFlipCrux`).  As a result, each pattern lemma has a complement form:
the same configuration is not possible in the family of the complements.

The base lemmas are real-only.  The complement forms are real-only for the same cause.

## The contents

1. **The transport.**  `Gtz.pattern_chartArgmaxFamily_levelFlipCrux_iff` moves a family
   predicate between the argmax family of the level flip and the complement image.
   `Gtz.mem_chartArgmaxFamily_levelFlipCrux_iff` is the same fact for one triple.
   `Gtz.SixThreeCrux.false_of_pattern_compl` is the general complement form: a family predicate
   that no argmax family satisfies is false at each complement image.

2. **The complement form of each pattern of the base.**  The hypothesis is the pattern in the
   image of the argmax family under the complement:
   `Gtz.SixThreeCrux.false_of_cConfiguration_compl`,
   `Gtz.SixThreeCrux.false_of_linkEight_compl`,
   `Gtz.SixThreeCrux.false_of_splitSeven_compl`,
   `Gtz.SixThreeCrux.false_of_fanSeven_compl`,
   `Gtz.SixThreeCrux.false_of_planeEight_compl`,
   `Gtz.SixThreeCrux.false_of_isTightFourSet_compl`,
   `Gtz.SixThreeCrux.false_of_n10254_compl`,
   `Gtz.SixThreeCrux.false_of_n1037_compl`,
   `Gtz.SixThreeCrux.false_of_k4Link_compl`,
   `Gtz.SixThreeCrux.false_of_dp8Z_compl` and
   `Gtz.SixThreeCrux.false_of_dp8ZPrime_compl`.

3. **The explicit forms, with no image.**
   * THE PAIR STAR is the complement of a tight four-set.  For two distinct labels `p` and `q`,
     the four triples `{p, q, x}` are not all in the argmax family
     (`Gtz.SixThreeCrux.false_of_pairStar_mem_chartArgmaxFamily`,
     `Gtz.SixThreeCrux.false_of_forall_pairStar_mem_chartArgmaxFamily` and
     `Gtz.SixThreeCrux.exists_pairStar_not_mem_chartArgmaxFamily`).
   * The complement of the C-configuration.  For six distinct labels `f, c, c', h₁, h₂, h₃`,
     the seven triples `{f, c, c'}`, `{f, c, hᵢ}` and `{f, c', hᵢ}` are not all in the argmax
     family (`Gtz.SixThreeCrux.false_of_coCConfiguration_mem_chartArgmaxFamily`).

4. **A consequence of the pair star.**  DP8 contains the pair star of `u` and `w`.  So no crux
   has DP8 in its argmax family, with no satellite triple
   (`Gtz.SixThreeCrux.false_of_doublePlane_mem_chartArgmaxFamily` and its complement form
   `Gtz.SixThreeCrux.false_of_doublePlane_compl`).

5. **The co-cover fact.**  For each label, there is an argmax triple that does not contain the
   label (`Gtz.SixThreeCrux.exists_not_mem_chartArgmaxFamily`).  This is the level flip of
   `Gtz.SixThreeCrux.exists_mem_chartArgmaxFamily`.

## What is new in the complement forms

An exact check by script over the 720 relabels (not a kernel fact) compares each pattern with
its complement form.  N10254, N1037 and the K4 link are equal to their complement forms after a
relabel.  The complement form of each other pattern of the base contains a tight four-set or a
pair star.  The same check finds a pair star in LINK8, SPLIT7, PLANE8 and DP8, and a tight
four-set in the C-configuration and in FAN7.  So the pair star is the one new minimal pattern
of this module.

## The `Fin 6` facts

`Gtz.ComplementPattern.compl_triple_of_injective` gives the complement of a triple of six
distinct labels.  `Gtz.ComplementPattern.exists_four_outside_pair` gives four more distinct
labels for a pair of distinct labels.  The proofs use `decide` on small finite statements.

## Reused tree names

`Gtz.levelFlipCrux`, `Gtz.chartArgmaxFamily_levelFlipCrux`,
`Gtz.SixThreeCrux.exists_mem_chartArgmaxFamily`, `Gtz.RungFourteen.injective_of_distinct6`,
`Gtz.IsCConfiguration`, `Gtz.IsLinkEightConfiguration`, `Gtz.IsSplitSevenConfiguration`,
`Gtz.IsFanSevenConfiguration`, `Gtz.IsPlaneEightConfiguration`, `Gtz.IsTightFourSet`,
`Gtz.IsN10254Configuration`, `Gtz.IsN1037Configuration`, `Gtz.IsDoublePlaneConfiguration` and
the eleven crux theorems of these patterns come from the tree.
-/
import Mathlib
import Gtz.Wave.DoublePlaneZ
import Gtz.Wave.ContractedRowFlip

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Gtz

/-! ## The `Fin 6` facts -/

namespace ComplementPattern

/-- A triple is in the complement image of a family if and only if the complement of the
triple is in the family. -/
theorem mem_image_compl_iff {family : Finset (Finset (Fin 6))} {triple : Finset (Fin 6)} :
    triple ∈ family.image (fun T => Tᶜ) ↔ tripleᶜ ∈ family := by
  constructor
  · intro himage
    obtain ⟨T, hT, rfl⟩ := Finset.mem_image.mp himage
    rw [compl_compl]
    exact hT
  · intro hcompl
    exact Finset.mem_image.mpr ⟨tripleᶜ, hcompl, compl_compl triple⟩

/-- A triple is in the complement image of a family when the complement of the triple is a
known member of the family. -/
theorem mem_image_compl_of_compl_eq {family : Finset (Finset (Fin 6))}
    {triple other : Finset (Fin 6)} (hcompl : tripleᶜ = other) (hmem : other ∈ family) :
    triple ∈ family.image (fun T => Tᶜ) := by
  rw [mem_image_compl_iff, hcompl]
  exact hmem

/-- **The complement of a triple of six distinct labels.**  The six values of an injective
map `labels : Fin 6 → Fin 6` are all the labels.  The complement of the triple of the first
three values is the triple of the last three values. -/
theorem compl_triple_of_injective {labels : Fin 6 → Fin 6} (hinj : Function.Injective labels) :
    ({labels 0, labels 1, labels 2} : Finset (Fin 6))ᶜ = {labels 3, labels 4, labels 5} := by
  ext x
  obtain ⟨i, rfl⟩ := (Finite.injective_iff_surjective.mp hinj) x
  simp only [Finset.mem_compl, Finset.mem_insert, Finset.mem_singleton, hinj.eq_iff]
  revert i
  decide

/-- The complement of a triple of six distinct labels, with the labels in a different order.
The map `order` is an injective map of the six positions. -/
theorem compl_triple_comp {labels : Fin 6 → Fin 6} (hinj : Function.Injective labels)
    {order : Fin 6 → Fin 6} (horder : Function.Injective order) :
    ({labels (order 0), labels (order 1), labels (order 2)} : Finset (Fin 6))ᶜ
      = {labels (order 3), labels (order 4), labels (order 5)} :=
  compl_triple_of_injective (hinj.comp horder)

/-- Two distinct labels of `Fin 6` have four more distinct labels.  The statement has the
conditions of each label before the next quantifier, so `decide` stops a bad branch early. -/
theorem exists_four_outside_pair_aux : ∀ p q : Fin 6, p ≠ q →
    ∃ x₁ : Fin 6, p ≠ x₁ ∧ q ≠ x₁ ∧
      ∃ x₂ : Fin 6, p ≠ x₂ ∧ q ≠ x₂ ∧ x₁ ≠ x₂ ∧
        ∃ x₃ : Fin 6, p ≠ x₃ ∧ q ≠ x₃ ∧ x₁ ≠ x₃ ∧ x₂ ≠ x₃ ∧
          ∃ x₄ : Fin 6, p ≠ x₄ ∧ q ≠ x₄ ∧ x₁ ≠ x₄ ∧ x₂ ≠ x₄ ∧ x₃ ≠ x₄ := by
  decide

/-- Two distinct labels `p` and `q` of `Fin 6` have four more labels `x₁, x₂, x₃, x₄`, and
the six labels are distinct. -/
theorem exists_four_outside_pair {p q : Fin 6} (hpq : p ≠ q) :
    ∃ x₁ x₂ x₃ x₄ : Fin 6, Function.Injective ![p, q, x₁, x₂, x₃, x₄] := by
  obtain ⟨x₁, hp₁, hq₁, x₂, hp₂, hq₂, h₁₂, x₃, hp₃, hq₃, h₁₃, h₂₃, x₄, hp₄, hq₄, h₁₄, h₂₄, h₃₄⟩ :=
    exists_four_outside_pair_aux p q hpq
  exact ⟨x₁, x₂, x₃, x₄, RungFourteen.injective_of_distinct6 hpq hp₁ hp₂ hp₃ hp₄ hq₁ hq₂ hq₃ hq₄
    h₁₂ h₁₃ h₁₄ h₂₃ h₂₄ h₃₄⟩

end ComplementPattern

open ComplementPattern

/-! ## The transport through the level flip -/

/-- **THE TRANSPORT OF A FAMILY PREDICATE.**  A family predicate is true at the argmax family
of the level flip of a crux if and only if it is true at the complement image of the argmax
family of the crux.  The cause is `Gtz.chartArgmaxFamily_levelFlipCrux`. -/
theorem pattern_chartArgmaxFamily_levelFlipCrux_iff (crux : SixThreeCrux)
    (pattern : Finset (Finset (Fin 6)) → Prop) :
    pattern (chartArgmaxFamily (chartPointOfDesign (levelFlipCrux crux).design))
      ↔ pattern ((chartArgmaxFamily (chartPointOfDesign crux.design)).image fun T => Tᶜ) := by
  rw [chartArgmaxFamily_levelFlipCrux]

/-- A triple is in the argmax family of the level flip of a crux if and only if the
complement of the triple is in the argmax family of the crux. -/
theorem mem_chartArgmaxFamily_levelFlipCrux_iff (crux : SixThreeCrux)
    {triple : Finset (Fin 6)} :
    triple ∈ chartArgmaxFamily (chartPointOfDesign (levelFlipCrux crux).design)
      ↔ tripleᶜ ∈ chartArgmaxFamily (chartPointOfDesign crux.design) := by
  rw [chartArgmaxFamily_levelFlipCrux]
  exact mem_image_compl_iff

/-- **THE GENERAL COMPLEMENT FORM OF A PATTERN LEMMA.**  Let `pattern` be a family predicate
that the argmax family of no crux satisfies.  Then the complement image of the argmax family
of no crux satisfies `pattern`.  The proof applies the hypothesis to the level flip
`Gtz.levelFlipCrux`, and the argmax family of the level flip is the complement image
(`Gtz.pattern_chartArgmaxFamily_levelFlipCrux_iff`). -/
theorem SixThreeCrux.false_of_pattern_compl (crux : SixThreeCrux)
    {pattern : Finset (Finset (Fin 6)) → Prop}
    (hforbidden : ∀ other : SixThreeCrux,
      pattern (chartArgmaxFamily (chartPointOfDesign other.design)) → False)
    (hpattern : pattern
      ((chartArgmaxFamily (chartPointOfDesign crux.design)).image fun T => Tᶜ)) : False :=
  hforbidden (levelFlipCrux crux)
    ((pattern_chartArgmaxFamily_levelFlipCrux_iff crux pattern).mpr hpattern)

/-! ## The complement form of each pattern of the base -/

/-- **NO C-CONFIGURATION IN THE COMPLEMENT IMAGE.**  The complements of the argmax triples of
a crux do not contain a C-configuration.  This is
`Gtz.SixThreeCrux.false_of_cConfiguration_mem_chartArgmaxFamily` at the level flip.
Real-only. -/
theorem SixThreeCrux.false_of_cConfiguration_compl (crux : SixThreeCrux) {j k l c c' : Fin 6}
    (hconfig : IsCConfiguration
      ((chartArgmaxFamily (chartPointOfDesign crux.design)).image fun T => Tᶜ) j k l c c') :
    False :=
  crux.false_of_pattern_compl (pattern := fun family => IsCConfiguration family j k l c c')
    (fun other hother => other.false_of_cConfiguration_mem_chartArgmaxFamily hother) hconfig

/-- **NO LINK8 IN THE COMPLEMENT IMAGE.**  The complements of the argmax triples of a crux do
not contain a LINK8 configuration.  This is
`Gtz.SixThreeCrux.false_of_linkEight_mem_chartArgmaxFamily` at the level flip.  Real-only. -/
theorem SixThreeCrux.false_of_linkEight_compl (crux : SixThreeCrux) {z u x x' y y' : Fin 6}
    (hconfig : IsLinkEightConfiguration
      ((chartArgmaxFamily (chartPointOfDesign crux.design)).image fun T => Tᶜ) z u x x' y y') :
    False :=
  crux.false_of_pattern_compl
    (pattern := fun family => IsLinkEightConfiguration family z u x x' y y')
    (fun other hother => other.false_of_linkEight_mem_chartArgmaxFamily hother) hconfig

/-- **NO SPLIT7 IN THE COMPLEMENT IMAGE.**  The complements of the argmax triples of a crux do
not contain a SPLIT7 configuration.  This is
`Gtz.SixThreeCrux.false_of_splitSeven_mem_chartArgmaxFamily` at the level flip.  Real-only. -/
theorem SixThreeCrux.false_of_splitSeven_compl (crux : SixThreeCrux)
    {z w₁ w₂ w₃ w₄ v : Fin 6}
    (hconfig : IsSplitSevenConfiguration
      ((chartArgmaxFamily (chartPointOfDesign crux.design)).image fun T => Tᶜ)
      z w₁ w₂ w₃ w₄ v) : False :=
  crux.false_of_pattern_compl
    (pattern := fun family => IsSplitSevenConfiguration family z w₁ w₂ w₃ w₄ v)
    (fun other hother => other.false_of_splitSeven_mem_chartArgmaxFamily hother) hconfig

/-- **NO FAN7 IN THE COMPLEMENT IMAGE.**  The complements of the argmax triples of a crux do
not contain a FAN7 configuration.  This is
`Gtz.SixThreeCrux.false_of_fanSeven_mem_chartArgmaxFamily` at the level flip.  Real-only. -/
theorem SixThreeCrux.false_of_fanSeven_compl (crux : SixThreeCrux) {z w₁ w₂ w₃ w₄ : Fin 6}
    (hconfig : IsFanSevenConfiguration
      ((chartArgmaxFamily (chartPointOfDesign crux.design)).image fun T => Tᶜ)
      z w₁ w₂ w₃ w₄) : False :=
  crux.false_of_pattern_compl
    (pattern := fun family => IsFanSevenConfiguration family z w₁ w₂ w₃ w₄)
    (fun other hother => other.false_of_fanSeven_mem_chartArgmaxFamily hother) hconfig

/-- **NO PLANE8 IN THE COMPLEMENT IMAGE.**  The complements of the argmax triples of a crux do
not contain a PLANE8 configuration.  This is
`Gtz.SixThreeCrux.false_of_planeEight_mem_chartArgmaxFamily` at the level flip.  Real-only. -/
theorem SixThreeCrux.false_of_planeEight_compl (crux : SixThreeCrux)
    {l j k c₁ c₂ c₃ : Fin 6}
    (hconfig : IsPlaneEightConfiguration
      ((chartArgmaxFamily (chartPointOfDesign crux.design)).image fun T => Tᶜ)
      l j k c₁ c₂ c₃) : False :=
  crux.false_of_pattern_compl
    (pattern := fun family => IsPlaneEightConfiguration family l j k c₁ c₂ c₃)
    (fun other hother => other.false_of_planeEight_mem_chartArgmaxFamily hother) hconfig

/-- **NO TIGHT FOUR-SET IN THE COMPLEMENT IMAGE.**  The complements of the argmax triples of a
crux do not contain the four triples of a four-set.  This is
`Gtz.SixThreeCrux.false_of_isTightFourSet` at the level flip.  Real-only. -/
theorem SixThreeCrux.false_of_isTightFourSet_compl (crux : SixThreeCrux) {w x y z : Fin 6}
    (hconfig : IsTightFourSet
      ((chartArgmaxFamily (chartPointOfDesign crux.design)).image fun T => Tᶜ) w x y z) :
    False :=
  crux.false_of_pattern_compl (pattern := fun family => IsTightFourSet family w x y z)
    (fun other hother => other.false_of_isTightFourSet hother) hconfig

/-- **NO N10254 CONFIGURATION IN THE COMPLEMENT IMAGE.**  The complements of the argmax triples
of a crux do not contain an N10254 configuration.  This is
`Gtz.SixThreeCrux.false_of_n10254_mem_chartArgmaxFamily` at the level flip.  Real-only. -/
theorem SixThreeCrux.false_of_n10254_compl (crux : SixThreeCrux)
    {b₁ b₂ b₃ b₄ b₅ b₆ : Fin 6}
    (hconfig : IsN10254Configuration
      ((chartArgmaxFamily (chartPointOfDesign crux.design)).image fun T => Tᶜ)
      b₁ b₂ b₃ b₄ b₅ b₆) : False :=
  crux.false_of_pattern_compl
    (pattern := fun family => IsN10254Configuration family b₁ b₂ b₃ b₄ b₅ b₆)
    (fun other hother => other.false_of_n10254_mem_chartArgmaxFamily hother) hconfig

/-- **NO N1037 CONFIGURATION IN THE COMPLEMENT IMAGE.**  The complements of the argmax triples
of a crux do not contain an N1037 configuration.  This is
`Gtz.SixThreeCrux.false_of_n1037_mem_chartArgmaxFamily` at the level flip.  Real-only. -/
theorem SixThreeCrux.false_of_n1037_compl (crux : SixThreeCrux)
    {b₁ b₂ b₃ b₄ b₅ b₆ : Fin 6}
    (hconfig : IsN1037Configuration
      ((chartArgmaxFamily (chartPointOfDesign crux.design)).image fun T => Tᶜ)
      b₁ b₂ b₃ b₄ b₅ b₆) : False :=
  crux.false_of_pattern_compl
    (pattern := fun family => IsN1037Configuration family b₁ b₂ b₃ b₄ b₅ b₆)
    (fun other hother => other.false_of_n1037_mem_chartArgmaxFamily hother) hconfig

/-- **NO K4 LINK IN THE COMPLEMENT IMAGE.**  The six triples `z + p` (`p` a pair of
`w₁, w₂, w₃, w₄`) are not all complements of argmax triples of a crux.  This is
`Gtz.SixThreeCrux.false_of_k4Link_mem_chartArgmaxFamily` at the level flip.  Real-only. -/
theorem SixThreeCrux.false_of_k4Link_compl (crux : SixThreeCrux)
    {z w₁ w₂ w₃ w₄ : Fin 6} (hz₁ : z ≠ w₁) (hz₂ : z ≠ w₂) (hz₃ : z ≠ w₃) (hz₄ : z ≠ w₄)
    (h₁₂ : w₁ ≠ w₂) (h₁₃ : w₁ ≠ w₃) (h₁₄ : w₁ ≠ w₄) (h₂₃ : w₂ ≠ w₃) (h₂₄ : w₂ ≠ w₄)
    (h₃₄ : w₃ ≠ w₄)
    (m₁₂ : ({z, w₁, w₂} : Finset (Fin 6))
      ∈ (chartArgmaxFamily (chartPointOfDesign crux.design)).image fun T => Tᶜ)
    (m₁₃ : ({z, w₁, w₃} : Finset (Fin 6))
      ∈ (chartArgmaxFamily (chartPointOfDesign crux.design)).image fun T => Tᶜ)
    (m₁₄ : ({z, w₁, w₄} : Finset (Fin 6))
      ∈ (chartArgmaxFamily (chartPointOfDesign crux.design)).image fun T => Tᶜ)
    (m₂₃ : ({z, w₂, w₃} : Finset (Fin 6))
      ∈ (chartArgmaxFamily (chartPointOfDesign crux.design)).image fun T => Tᶜ)
    (m₂₄ : ({z, w₂, w₄} : Finset (Fin 6))
      ∈ (chartArgmaxFamily (chartPointOfDesign crux.design)).image fun T => Tᶜ)
    (m₃₄ : ({z, w₃, w₄} : Finset (Fin 6))
      ∈ (chartArgmaxFamily (chartPointOfDesign crux.design)).image fun T => Tᶜ) : False :=
  (levelFlipCrux crux).false_of_k4Link_mem_chartArgmaxFamily hz₁ hz₂ hz₃ hz₄ h₁₂ h₁₃ h₁₄ h₂₃ h₂₄
    h₃₄
    ((mem_chartArgmaxFamily_levelFlipCrux_iff crux).mpr (mem_image_compl_iff.mp m₁₂))
    ((mem_chartArgmaxFamily_levelFlipCrux_iff crux).mpr (mem_image_compl_iff.mp m₁₃))
    ((mem_chartArgmaxFamily_levelFlipCrux_iff crux).mpr (mem_image_compl_iff.mp m₁₄))
    ((mem_chartArgmaxFamily_levelFlipCrux_iff crux).mpr (mem_image_compl_iff.mp m₂₃))
    ((mem_chartArgmaxFamily_levelFlipCrux_iff crux).mpr (mem_image_compl_iff.mp m₂₄))
    ((mem_chartArgmaxFamily_levelFlipCrux_iff crux).mpr (mem_image_compl_iff.mp m₃₄))

/-- **NO DP8 AND Z IN THE COMPLEMENT IMAGE.**  The eight triples of DP8 and the triple
`Z = u h h'` are not all complements of argmax triples of a crux.  This is
`Gtz.SixThreeCrux.false_of_dp8Z_mem_chartArgmaxFamily` at the level flip.  Real-only. -/
theorem SixThreeCrux.false_of_dp8Z_compl (crux : SixThreeCrux) {u w h h' q q' : Fin 6}
    (hdp : IsDoublePlaneConfiguration
      ((chartArgmaxFamily (chartPointOfDesign crux.design)).image fun T => Tᶜ) u w h h' q q')
    (hZ : ({u, h, h'} : Finset (Fin 6))
      ∈ (chartArgmaxFamily (chartPointOfDesign crux.design)).image fun T => Tᶜ) : False :=
  crux.false_of_pattern_compl
    (pattern := fun family => IsDoublePlaneConfiguration family u w h h' q q'
      ∧ ({u, h, h'} : Finset (Fin 6)) ∈ family)
    (fun other hother => other.false_of_dp8Z_mem_chartArgmaxFamily hother.1 hother.2)
    ⟨hdp, hZ⟩

/-- **NO DP8 AND Z' IN THE COMPLEMENT IMAGE.**  The eight triples of DP8 and the triple
`Z' = w h h'` are not all complements of argmax triples of a crux.  This is
`Gtz.SixThreeCrux.false_of_dp8ZPrime_mem_chartArgmaxFamily` at the level flip.  Real-only. -/
theorem SixThreeCrux.false_of_dp8ZPrime_compl (crux : SixThreeCrux) {u w h h' q q' : Fin 6}
    (hdp : IsDoublePlaneConfiguration
      ((chartArgmaxFamily (chartPointOfDesign crux.design)).image fun T => Tᶜ) u w h h' q q')
    (hZ' : ({w, h, h'} : Finset (Fin 6))
      ∈ (chartArgmaxFamily (chartPointOfDesign crux.design)).image fun T => Tᶜ) : False :=
  crux.false_of_pattern_compl
    (pattern := fun family => IsDoublePlaneConfiguration family u w h h' q q'
      ∧ ({w, h, h'} : Finset (Fin 6)) ∈ family)
    (fun other hother => other.false_of_dp8ZPrime_mem_chartArgmaxFamily hother.1 hother.2)
    ⟨hdp, hZ'⟩

/-! ## The explicit forms -/

/-- **THE PAIR STAR: THE COMPLEMENT OF A TIGHT FOUR-SET.**  Let `p, q, x₁, x₂, x₃, x₄` be the
six labels.  The four triples `{p, q, xᵢ}` are not all in the argmax family of a crux.

The proof.  The complement of `{p, q, xᵢ}` is the triple of the three other labels `xⱼ`.  So
the four complements are the four triples of the four-set `x₁, x₂, x₃, x₄`, and
`Gtz.SixThreeCrux.false_of_isTightFourSet_compl` gives the result.  Real-only. -/
theorem SixThreeCrux.false_of_pairStar_mem_chartArgmaxFamily (crux : SixThreeCrux)
    {p q x₁ x₂ x₃ x₄ : Fin 6} (hinj : Function.Injective ![p, q, x₁, x₂, x₃, x₄])
    (m₁ : ({p, q, x₁} : Finset (Fin 6)) ∈ chartArgmaxFamily (chartPointOfDesign crux.design))
    (m₂ : ({p, q, x₂} : Finset (Fin 6)) ∈ chartArgmaxFamily (chartPointOfDesign crux.design))
    (m₃ : ({p, q, x₃} : Finset (Fin 6)) ∈ chartArgmaxFamily (chartPointOfDesign crux.design))
    (m₄ : ({p, q, x₄} : Finset (Fin 6)) ∈ chartArgmaxFamily (chartPointOfDesign crux.design)) :
    False := by
  have d : ∀ i j : Fin 6, i ≠ j →
      (![p, q, x₁, x₂, x₃, x₄] : Fin 6 → Fin 6) i ≠ ![p, q, x₁, x₂, x₃, x₄] j :=
    fun i j hij => hinj.ne hij
  have h₁₂ : x₁ ≠ x₂ := d 2 3 (by decide)
  have h₁₃ : x₁ ≠ x₃ := d 2 4 (by decide)
  have h₁₄ : x₁ ≠ x₄ := d 2 5 (by decide)
  have h₂₃ : x₂ ≠ x₃ := d 3 4 (by decide)
  have h₂₄ : x₂ ≠ x₄ := d 3 5 (by decide)
  have h₃₄ : x₃ ≠ x₄ := d 4 5 (by decide)
  have e₄ : ({x₁, x₂, x₃} : Finset (Fin 6))ᶜ = {p, q, x₄} :=
    compl_triple_comp (labels := ![p, q, x₁, x₂, x₃, x₄]) hinj
      (order := ![2, 3, 4, 0, 1, 5]) (by decide)
  have e₃ : ({x₁, x₂, x₄} : Finset (Fin 6))ᶜ = {p, q, x₃} :=
    compl_triple_comp (labels := ![p, q, x₁, x₂, x₃, x₄]) hinj
      (order := ![2, 3, 5, 0, 1, 4]) (by decide)
  have e₂ : ({x₁, x₃, x₄} : Finset (Fin 6))ᶜ = {p, q, x₂} :=
    compl_triple_comp (labels := ![p, q, x₁, x₂, x₃, x₄]) hinj
      (order := ![2, 4, 5, 0, 1, 3]) (by decide)
  have e₁ : ({x₂, x₃, x₄} : Finset (Fin 6))ᶜ = {p, q, x₁} :=
    compl_triple_comp (labels := ![p, q, x₁, x₂, x₃, x₄]) hinj
      (order := ![3, 4, 5, 0, 1, 2]) (by decide)
  exact crux.false_of_isTightFourSet_compl (w := x₁) (x := x₂) (y := x₃) (z := x₄)
    ⟨h₁₂, h₁₃, h₁₄, h₂₃, h₂₄, h₃₄, mem_image_compl_of_compl_eq e₄ m₄,
      mem_image_compl_of_compl_eq e₃ m₃, mem_image_compl_of_compl_eq e₂ m₂,
      mem_image_compl_of_compl_eq e₁ m₁⟩

/-- **THE PAIR STAR, WITH NO NAMES FOR THE FOUR OTHER LABELS.**  Let `p` and `q` be two
distinct labels.  The triples `{p, q, x}`, for all the labels `x` that are not `p` and not
`q`, are not all in the argmax family of a crux.  Real-only. -/
theorem SixThreeCrux.false_of_forall_pairStar_mem_chartArgmaxFamily (crux : SixThreeCrux)
    {p q : Fin 6} (hpq : p ≠ q)
    (hstar : ∀ x : Fin 6, x ≠ p → x ≠ q →
      ({p, q, x} : Finset (Fin 6)) ∈ chartArgmaxFamily (chartPointOfDesign crux.design)) :
    False := by
  obtain ⟨x₁, x₂, x₃, x₄, hinj⟩ := exists_four_outside_pair hpq
  have d : ∀ i j : Fin 6, i ≠ j →
      (![p, q, x₁, x₂, x₃, x₄] : Fin 6 → Fin 6) i ≠ ![p, q, x₁, x₂, x₃, x₄] j :=
    fun i j hij => hinj.ne hij
  have h₁p : x₁ ≠ p := d 2 0 (by decide)
  have h₁q : x₁ ≠ q := d 2 1 (by decide)
  have h₂p : x₂ ≠ p := d 3 0 (by decide)
  have h₂q : x₂ ≠ q := d 3 1 (by decide)
  have h₃p : x₃ ≠ p := d 4 0 (by decide)
  have h₃q : x₃ ≠ q := d 4 1 (by decide)
  have h₄p : x₄ ≠ p := d 5 0 (by decide)
  have h₄q : x₄ ≠ q := d 5 1 (by decide)
  exact crux.false_of_pairStar_mem_chartArgmaxFamily hinj (hstar x₁ h₁p h₁q)
    (hstar x₂ h₂p h₂q) (hstar x₃ h₃p h₃q) (hstar x₄ h₄p h₄q)

/-- **EACH PAIR HAS A THIRD LABEL OFF THE ARGMAX FAMILY.**  Let `p` and `q` be two distinct
labels of a crux.  Then there is a third label `x` such that the triple `{p, q, x}` is not in
the argmax family.  So each pair of labels is in a maximum of three argmax triples.
Real-only. -/
theorem SixThreeCrux.exists_pairStar_not_mem_chartArgmaxFamily (crux : SixThreeCrux)
    {p q : Fin 6} (hpq : p ≠ q) :
    ∃ x : Fin 6, x ≠ p ∧ x ≠ q ∧
      ({p, q, x} : Finset (Fin 6)) ∉ chartArgmaxFamily (chartPointOfDesign crux.design) :=
  Classical.byContradiction fun hnone =>
    crux.false_of_forall_pairStar_mem_chartArgmaxFamily hpq fun x hxp hxq =>
      Classical.byContradiction fun hx => hnone ⟨x, hxp, hxq, hx⟩

/-- **THE COMPLEMENT OF THE C-CONFIGURATION.**  Let `f, c, c', h₁, h₂, h₃` be the six labels.
The seven triples `{f, c, c'}`, `{f, c, hᵢ}` and `{f, c', hᵢ}` are not all in the argmax family
of a crux.  These are the seven triples that contain `f` and one or two of the labels `c`
and `c'`.

The proof.  The complement of `{f, c, c'}` is `{h₁, h₂, h₃}`.  The complement of `{f, c, hᵢ}`
is `c'` with the two other labels `hⱼ`, and the complement of `{f, c', hᵢ}` is `c` with the
two other labels `hⱼ`.  So the seven complements are a C-configuration at `h₁, h₂, h₃, c, c'`,
and `Gtz.SixThreeCrux.false_of_cConfiguration_compl` gives the result.  Real-only.

A note.  This statement is weaker than the pair star.  The four triples `{f, c, c'}` and
`{f, c, hᵢ}` are the pair star of `f` and `c`, and the example after this theorem is the kernel
check. -/
theorem SixThreeCrux.false_of_coCConfiguration_mem_chartArgmaxFamily (crux : SixThreeCrux)
    {f c c' h₁ h₂ h₃ : Fin 6} (hinj : Function.Injective ![f, c, c', h₁, h₂, h₃])
    (m₀ : ({f, c, c'} : Finset (Fin 6)) ∈ chartArgmaxFamily (chartPointOfDesign crux.design))
    (m₁ : ({f, c, h₁} : Finset (Fin 6)) ∈ chartArgmaxFamily (chartPointOfDesign crux.design))
    (m₂ : ({f, c, h₂} : Finset (Fin 6)) ∈ chartArgmaxFamily (chartPointOfDesign crux.design))
    (m₃ : ({f, c, h₃} : Finset (Fin 6)) ∈ chartArgmaxFamily (chartPointOfDesign crux.design))
    (m₁' : ({f, c', h₁} : Finset (Fin 6)) ∈ chartArgmaxFamily (chartPointOfDesign crux.design))
    (m₂' : ({f, c', h₂} : Finset (Fin 6)) ∈ chartArgmaxFamily (chartPointOfDesign crux.design))
    (m₃' : ({f, c', h₃} : Finset (Fin 6)) ∈ chartArgmaxFamily (chartPointOfDesign crux.design)) :
    False := by
  have d : ∀ i j : Fin 6, i ≠ j →
      (![f, c, c', h₁, h₂, h₃] : Fin 6 → Fin 6) i ≠ ![f, c, c', h₁, h₂, h₃] j :=
    fun i j hij => hinj.ne hij
  have d₁₂ : h₁ ≠ h₂ := d 3 4 (by decide)
  have d₁₃ : h₁ ≠ h₃ := d 3 5 (by decide)
  have d₂₃ : h₂ ≠ h₃ := d 4 5 (by decide)
  have dc₁ : c ≠ h₁ := d 1 3 (by decide)
  have dc₂ : c ≠ h₂ := d 1 4 (by decide)
  have dc₃ : c ≠ h₃ := d 1 5 (by decide)
  have dc'₁ : c' ≠ h₁ := d 2 3 (by decide)
  have dc'₂ : c' ≠ h₂ := d 2 4 (by decide)
  have dc'₃ : c' ≠ h₃ := d 2 5 (by decide)
  have dcc' : c ≠ c' := d 1 2 (by decide)
  have e₀ : ({h₁, h₂, h₃} : Finset (Fin 6))ᶜ = {f, c, c'} :=
    compl_triple_comp (labels := ![f, c, c', h₁, h₂, h₃]) hinj
      (order := ![3, 4, 5, 0, 1, 2]) (by decide)
  have e₁' : ({c, h₂, h₃} : Finset (Fin 6))ᶜ = {f, c', h₁} :=
    compl_triple_comp (labels := ![f, c, c', h₁, h₂, h₃]) hinj
      (order := ![1, 4, 5, 0, 2, 3]) (by decide)
  have e₂' : ({c, h₁, h₃} : Finset (Fin 6))ᶜ = {f, c', h₂} :=
    compl_triple_comp (labels := ![f, c, c', h₁, h₂, h₃]) hinj
      (order := ![1, 3, 5, 0, 2, 4]) (by decide)
  have e₃' : ({c, h₁, h₂} : Finset (Fin 6))ᶜ = {f, c', h₃} :=
    compl_triple_comp (labels := ![f, c, c', h₁, h₂, h₃]) hinj
      (order := ![1, 3, 4, 0, 2, 5]) (by decide)
  have e₁ : ({c', h₂, h₃} : Finset (Fin 6))ᶜ = {f, c, h₁} :=
    compl_triple_comp (labels := ![f, c, c', h₁, h₂, h₃]) hinj
      (order := ![2, 4, 5, 0, 1, 3]) (by decide)
  have e₂ : ({c', h₁, h₃} : Finset (Fin 6))ᶜ = {f, c, h₂} :=
    compl_triple_comp (labels := ![f, c, c', h₁, h₂, h₃]) hinj
      (order := ![2, 3, 5, 0, 1, 4]) (by decide)
  have e₃ : ({c', h₁, h₂} : Finset (Fin 6))ᶜ = {f, c, h₃} :=
    compl_triple_comp (labels := ![f, c, c', h₁, h₂, h₃]) hinj
      (order := ![2, 3, 4, 0, 1, 5]) (by decide)
  exact crux.false_of_cConfiguration_compl (j := h₁) (k := h₂) (l := h₃) (c := c) (c' := c')
    ⟨d₁₂, d₁₃, d₂₃, dc₁, dc₂, dc₃, dc'₁, dc'₂, dc'₃, dcc',
      mem_image_compl_of_compl_eq e₀ m₀, mem_image_compl_of_compl_eq e₁' m₁',
      mem_image_compl_of_compl_eq e₂' m₂', mem_image_compl_of_compl_eq e₃' m₃',
      mem_image_compl_of_compl_eq e₁ m₁, mem_image_compl_of_compl_eq e₂ m₂,
      mem_image_compl_of_compl_eq e₃ m₃⟩

/-- The kernel check of the note in the last docstring.  The four triples `{f, c, c'}` and
`{f, c, hᵢ}` of the complement of the C-configuration are the pair star of `f` and `c`.  So
`Gtz.SixThreeCrux.false_of_pairStar_mem_chartArgmaxFamily` gives `False` from four of the seven
triples, and the three triples `{f, c', hᵢ}` are not necessary. -/
example (crux : SixThreeCrux) {f c c' h₁ h₂ h₃ : Fin 6}
    (hinj : Function.Injective ![f, c, c', h₁, h₂, h₃])
    (m₀ : ({f, c, c'} : Finset (Fin 6)) ∈ chartArgmaxFamily (chartPointOfDesign crux.design))
    (m₁ : ({f, c, h₁} : Finset (Fin 6)) ∈ chartArgmaxFamily (chartPointOfDesign crux.design))
    (m₂ : ({f, c, h₂} : Finset (Fin 6)) ∈ chartArgmaxFamily (chartPointOfDesign crux.design))
    (m₃ : ({f, c, h₃} : Finset (Fin 6)) ∈ chartArgmaxFamily (chartPointOfDesign crux.design)) :
    False :=
  crux.false_of_pairStar_mem_chartArgmaxFamily hinj m₀ m₁ m₂ m₃

/-! ## A consequence of the pair star: DP8 with no satellite triple -/

/-- **NO CRUX HAS DP8 IN ITS ARGMAX FAMILY.**  The four triples `u w h`, `u w h'`, `u w q` and
`u w q'` of DP8 are the pair star of `u` and `w`.  So
`Gtz.SixThreeCrux.false_of_pairStar_mem_chartArgmaxFamily` gives the result, and the satellite
triple `Z` of `Gtz.SixThreeCrux.false_of_dp8Z_mem_chartArgmaxFamily` is not necessary.  The four
other triples of DP8 are not used.  Real-only. -/
theorem SixThreeCrux.false_of_doublePlane_mem_chartArgmaxFamily (crux : SixThreeCrux)
    {u w h h' q q' : Fin 6}
    (hdp : IsDoublePlaneConfiguration (chartArgmaxFamily (chartPointOfDesign crux.design))
      u w h h' q q') : False := by
  obtain ⟨hinj, m₁, m₂, m₃, m₄, -, -, -, -⟩ := hdp
  exact crux.false_of_pairStar_mem_chartArgmaxFamily hinj m₁ m₂ m₃ m₄

/-- **NO DP8 IN THE COMPLEMENT IMAGE.**  The complements of the argmax triples of a crux do
not contain a DP8 configuration.  This is
`Gtz.SixThreeCrux.false_of_doublePlane_mem_chartArgmaxFamily` at the level flip.  Real-only. -/
theorem SixThreeCrux.false_of_doublePlane_compl (crux : SixThreeCrux) {u w h h' q q' : Fin 6}
    (hdp : IsDoublePlaneConfiguration
      ((chartArgmaxFamily (chartPointOfDesign crux.design)).image fun T => Tᶜ) u w h h' q q') :
    False :=
  crux.false_of_pattern_compl
    (pattern := fun family => IsDoublePlaneConfiguration family u w h h' q q')
    (fun other hother => other.false_of_doublePlane_mem_chartArgmaxFamily hother) hdp

/-! ## The co-cover fact -/

/-- **EACH LABEL OF A CRUX IS OFF AN ARGMAX TRIPLE.**  For each label of a crux, there is an
argmax triple that does not contain the label.  The level flip `Gtz.levelFlipCrux` is a crux,
so the label is in an argmax triple of the level flip
(`Gtz.SixThreeCrux.exists_mem_chartArgmaxFamily`).  The complement of that triple is an argmax
triple of the crux (`Gtz.mem_chartArgmaxFamily_levelFlipCrux_iff`), and it does not contain the
label. -/
theorem SixThreeCrux.exists_not_mem_chartArgmaxFamily (crux : SixThreeCrux)
    (atomIndex : Fin 6) :
    ∃ block ∈ chartArgmaxFamily (chartPointOfDesign crux.design), atomIndex ∉ block := by
  obtain ⟨block, hblock, hin⟩ := (levelFlipCrux crux).exists_mem_chartArgmaxFamily atomIndex
  rw [mem_chartArgmaxFamily_levelFlipCrux_iff] at hblock
  exact ⟨blockᶜ, hblock, fun hout => (Finset.mem_compl.mp hout) hin⟩

end Gtz
