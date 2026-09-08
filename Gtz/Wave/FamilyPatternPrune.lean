import Gtz.Wave.SixPositiveMultipliers
import Gtz.Wave.LeakResolvent

/-!
# The family pattern prune at a count-six crux

`Gtz.SixThreeCrux.two_mul_card_degree_one_add_card_degree_two_le_three` bounds the atoms of
low degree in the positive blocks of a count-six crux, `2 n_1 + n_2 ≤ 3`.  The level flip
carries a count-six crux to a count-six crux with the COMPLEMENTARY family
(`Gtz.chartArgmaxFamily_levelFlipCrux`) and with the transported selection
(`Gtz.levelFlipCrux_selection`), and the flipped multiplier is positive exactly on the
complements of the positive blocks (`Gtz.flipMultiplier_pos_iff`).  So the degree law applies
at the flipped crux as well, and there it bounds the atoms of HIGH degree.

## The dual degree

An atom lies in the complement of a block exactly when it misses the block, so the degree of
an atom in the flipped positive blocks is `m_+ - d_c`
(`SixThreeCrux.positiveDegree_flipMultiplier_add_positiveDegree`).  The degree law at the
flipped crux therefore reads

    2 · #{c : d_c + 1 = m_+} + #{c : d_c + 2 = m_+} ≤ 3

(`SixThreeCrux.two_mul_card_degree_top_add_card_degree_next_le_three`).  The dual law needs
only the tight selection, the assembly diagonal, the nonnegative multiplier and the
commutation: the annihilator clause, the multiplier sum and the weight sum of the flipped crux
come from `Gtz.levelFlipCrux_selection` and not from their primal forms.

## What the dual law kills

At `m_+ = 6` the dual law repeats the primal one: the degree sum gives
`2 n_1 + n_2 = n_4 + 2 n_5` there, so the two sides of the two laws agree.

At `m_+ = 5` the dual law is new.  The landed
`SixThreeCrux.positiveDegree_le_three_of_card_filter_pos_eq_five` gives `n_4 = 0`, so the dual
law reads `n_3 ≤ 3`.  With the degree sum `n_1 + 2 n_2 + 3 n_3 = 15`, the atom count
`n_1 + n_2 + n_3 = 6` and the primal law `2 n_1 + n_2 ≤ 3`, the only solution is
`(n_1, n_2, n_3) = (0, 3, 3)`
(`SixThreeCrux.card_degree_of_card_filter_pos_eq_five`).  So at five positive multipliers
EVERY atom lies in exactly two or exactly three positive blocks, three atoms of each
(`SixThreeCrux.positiveDegree_eq_two_or_eq_three_of_card_filter_pos_eq_five`).  The degree
sequence `(3,3,3,3,2,1)` is excluded, and only `(3,3,3,2,2,2)` stays.

## The enumeration this prunes

`scratchpad/fakecrux/qfamprune2.jl` (`logs/qfamprune2.log`) enumerates the 37500 covering
six-families of triples of six atoms and every positive support of size five and six.  With
the covering law, `1 ≤ d_c` (`Gtz.exists_pos_multiplier_mem`), `d_c ≤ m_+ - 1`
(`Gtz.exists_pos_multiplier_not_mem`), `5 ≤ m_+`
(`Gtz.SixThreeCrux.five_le_card_filter_pos_multiplier`), the degree law and the
complementary-pair kill (`Gtz.false_of_complementary_pair`), 3720 labelled five-block supports
survive in eleven classes up to relabelling.  The dual law of this module cuts them to 2100 in
SEVEN classes, all of degree sequence `(3,3,3,2,2,2)`.  At six positive blocks 33480 supports
survive in 74 classes, and the dual law removes none of them.
-/

namespace Gtz

open Matrix

variable (crux : SixThreeCrux)

section Flip

variable {tightDir : Finset (Fin 6) → (Fin 6 → ℝ)} {multiplier : Finset (Fin 6) → ℝ}

/-- The positive support of the flipped selection is the image of the positive support under
complement.  `Gtz.card_filter_pos_flipMultiplier` carries this equality inside its proof and
records only the cardinality. -/
theorem filter_pos_flipMultiplier_eq_image
    (htight : ∀ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
      IsChartTightDirection (chartPointOfDesign crux.design).chart
        (chartPointOfDesign crux.design).weight
        (chartObjective (chartPointOfDesign crux.design)) triple (tightDir triple)) :
    ((chartArgmaxFamily (chartPointOfDesign (levelFlipCrux crux).design)).filter
        fun selected => 0 < flipMultiplier crux tightDir multiplier selected)
      = ((chartArgmaxFamily (chartPointOfDesign crux.design)).filter
        fun triple => 0 < multiplier triple).image (fun triple => tripleᶜ) := by
  classical
  ext selected
  constructor
  · intro hmemsel
    rw [Finset.mem_filter, chartArgmaxFamily_levelFlipCrux] at hmemsel
    obtain ⟨hmemE, hposE⟩ := hmemsel
    obtain ⟨triple, hmem, hsel⟩ := Finset.mem_image.mp hmemE
    rw [← hsel] at hposE ⊢
    exact Finset.mem_image.mpr ⟨triple, Finset.mem_filter.mpr ⟨hmem,
      (flipMultiplier_pos_iff crux htight hmem).mp hposE⟩, rfl⟩
  · intro hmemsel
    obtain ⟨triple, hmemT, hsel⟩ := Finset.mem_image.mp hmemsel
    rw [Finset.mem_filter] at hmemT
    rw [← hsel, Finset.mem_filter, chartArgmaxFamily_levelFlipCrux]
    exact ⟨Finset.mem_image.mpr ⟨triple, hmemT.1, rfl⟩,
      (flipMultiplier_pos_iff crux htight hmemT.1).mpr hmemT.2⟩

/-- **THE DUAL DEGREE.**  The degree of an atom in the flipped positive blocks and its degree
in the primal positive blocks add to the number of positive blocks, because an atom lies in the
complement of a block exactly when it misses the block. -/
theorem SixThreeCrux.positiveDegree_flipMultiplier_add_positiveDegree
    (htight : ∀ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
      IsChartTightDirection (chartPointOfDesign crux.design).chart
        (chartPointOfDesign crux.design).weight
        (chartObjective (chartPointOfDesign crux.design)) triple (tightDir triple))
    (atomIndex : Fin 6) :
    positiveDegree (chartArgmaxFamily (chartPointOfDesign (levelFlipCrux crux).design))
        (flipMultiplier crux tightDir multiplier) atomIndex
      + positiveDegree (chartArgmaxFamily (chartPointOfDesign crux.design)) multiplier atomIndex
      = ((chartArgmaxFamily (chartPointOfDesign crux.design)).filter
        fun triple => 0 < multiplier triple).card := by
  classical
  have hinj : Function.Injective (fun triple : Finset (Fin 6) => tripleᶜ) := by
    intro a b hab
    have := congrArg (fun selected : Finset (Fin 6) => selectedᶜ) hab
    simpa using this
  set pos := (chartArgmaxFamily (chartPointOfDesign crux.design)).filter
    fun triple => 0 < multiplier triple with hpos
  have hstep : ((pos.image fun triple : Finset (Fin 6) => tripleᶜ).filter
        fun selected => atomIndex ∈ selected)
      = (pos.filter fun triple => atomIndex ∉ triple).image
        fun triple : Finset (Fin 6) => tripleᶜ := by
    ext selected
    simp only [Finset.mem_filter, Finset.mem_image]
    constructor
    · rintro ⟨⟨triple, hmem, hsel⟩, hin⟩
      refine ⟨triple, ⟨hmem, ?_⟩, hsel⟩
      rw [← hsel, Finset.mem_compl] at hin
      exact hin
    · rintro ⟨triple, ⟨hmem, hnot⟩, hsel⟩
      refine ⟨⟨triple, hmem, hsel⟩, ?_⟩
      rw [← hsel, Finset.mem_compl]
      exact hnot
  have hflip : positiveDegree (chartArgmaxFamily (chartPointOfDesign (levelFlipCrux crux).design))
        (flipMultiplier crux tightDir multiplier) atomIndex
      = (pos.filter fun triple => atomIndex ∉ triple).card := by
    rw [positiveDegree, filter_pos_flipMultiplier_eq_image crux htight, ← hpos, hstep,
      Finset.card_image_of_injective _ hinj]
  have hown : positiveDegree (chartArgmaxFamily (chartPointOfDesign crux.design)) multiplier
      atomIndex = (pos.filter fun triple => atomIndex ∈ triple).card := by
    rw [positiveDegree, ← hpos]
  rw [hflip, hown, add_comm]
  exact Finset.card_filter_add_card_filter_not (s := pos)
    (p := fun triple : Finset (Fin 6) => atomIndex ∈ triple)

/-- **THE DUAL DEGREE LAW.**  The landed degree law at the flipped crux: at a count-six crux,
twice the number of atoms of degree `m_+ - 1` plus the number of atoms of degree `m_+ - 2` is
at most three. -/
theorem SixThreeCrux.two_mul_card_degree_top_add_card_degree_next_le_three
    (hsix : (chartArgmaxFamily (chartPointOfDesign crux.design)).card = 6)
    (htight : ∀ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
      IsChartTightDirection (chartPointOfDesign crux.design).chart
        (chartPointOfDesign crux.design).weight
        (chartObjective (chartPointOfDesign crux.design)) triple (tightDir triple))
    (hassembly : ∀ atomIndex : Fin 6,
      ∑ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
        multiplier triple * tightDir triple atomIndex ^ 2 = (6 : ℝ)⁻¹)
    (hnonneg : ∀ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
      0 ≤ multiplier triple)
    (hcommute : (chartPointOfDesign crux.design).chart
        * chartMultiplierAssembly (chartArgmaxFamily (chartPointOfDesign crux.design)) multiplier
          tightDir
      = chartMultiplierAssembly (chartArgmaxFamily (chartPointOfDesign crux.design)) multiplier
          tightDir * (chartPointOfDesign crux.design).chart) :
    2 * (Finset.univ.filter fun atomIndex : Fin 6 =>
          positiveDegree (chartArgmaxFamily (chartPointOfDesign crux.design)) multiplier
            atomIndex + 1
            = ((chartArgmaxFamily (chartPointOfDesign crux.design)).filter
              fun triple => 0 < multiplier triple).card).card
      + (Finset.univ.filter fun atomIndex : Fin 6 =>
          positiveDegree (chartArgmaxFamily (chartPointOfDesign crux.design)) multiplier
            atomIndex + 2
            = ((chartArgmaxFamily (chartPointOfDesign crux.design)).filter
              fun triple => 0 < multiplier triple).card).card ≤ 3 := by
  classical
  obtain ⟨htightE, hassemblyE, hannihilatorE, hnonnegE, hmulSumE, hweightSumE, hcommuteE⟩ :=
    levelFlipCrux_selection crux hcommute htight hassembly hnonneg
  have hsixE : (chartArgmaxFamily (chartPointOfDesign (levelFlipCrux crux).design)).card = 6 := by
    rw [card_chartArgmaxFamily_levelFlipCrux, hsix]
  have hlaw := (levelFlipCrux crux).two_mul_card_degree_one_add_card_degree_two_le_three hsixE
    htightE hassemblyE hannihilatorE hnonnegE hmulSumE hweightSumE hcommuteE
  have hadd := crux.positiveDegree_flipMultiplier_add_positiveDegree (multiplier := multiplier)
    htight
  have h1 : (Finset.univ.filter fun atomIndex : Fin 6 =>
        positiveDegree (chartArgmaxFamily (chartPointOfDesign (levelFlipCrux crux).design))
          (flipMultiplier crux tightDir multiplier) atomIndex = 1)
      = (Finset.univ.filter fun atomIndex : Fin 6 =>
        positiveDegree (chartArgmaxFamily (chartPointOfDesign crux.design)) multiplier
          atomIndex + 1
          = ((chartArgmaxFamily (chartPointOfDesign crux.design)).filter
            fun triple => 0 < multiplier triple).card) := by
    refine Finset.filter_congr fun atomIndex _ => ?_
    have h := hadd atomIndex
    omega
  have h2 : (Finset.univ.filter fun atomIndex : Fin 6 =>
        positiveDegree (chartArgmaxFamily (chartPointOfDesign (levelFlipCrux crux).design))
          (flipMultiplier crux tightDir multiplier) atomIndex = 2)
      = (Finset.univ.filter fun atomIndex : Fin 6 =>
        positiveDegree (chartArgmaxFamily (chartPointOfDesign crux.design)) multiplier
          atomIndex + 2
          = ((chartArgmaxFamily (chartPointOfDesign crux.design)).filter
            fun triple => 0 < multiplier triple).card) := by
    refine Finset.filter_congr fun atomIndex _ => ?_
    have h := hadd atomIndex
    omega
  rw [h1, h2] at hlaw
  exact hlaw

/-! ## The degree sequence at five positive multipliers -/

/-- **THE DEGREE SEQUENCE AT FIVE POSITIVE BLOCKS IS `(3,3,3,2,2,2)`.**  No atom lies in one
positive block, three atoms lie in two, and three atoms lie in three.  The primal degree law
gives `2 n_1 + n_2 = 3`, the dual degree law gives `n_3 ≤ 3`, and the two counts of the atoms
leave one solution. -/
theorem SixThreeCrux.card_degree_of_card_filter_pos_eq_five
    (hsix : (chartArgmaxFamily (chartPointOfDesign crux.design)).card = 6)
    (htight : ∀ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
      IsChartTightDirection (chartPointOfDesign crux.design).chart
        (chartPointOfDesign crux.design).weight
        (chartObjective (chartPointOfDesign crux.design)) triple (tightDir triple))
    (hassembly : ∀ atomIndex : Fin 6,
      ∑ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
        multiplier triple * tightDir triple atomIndex ^ 2 = (6 : ℝ)⁻¹)
    (hannihilator : ∀ direction : Fin 6 → ℝ, (∑ atomIndex : Fin 6, direction atomIndex = 0) →
      (∀ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
        ∑ atomIndex : Fin 6, direction atomIndex * tightDir triple atomIndex ^ 2 = 0) →
      direction = 0)
    (hnonneg : ∀ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
      0 ≤ multiplier triple)
    (hmulSum : ∑ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
      multiplier triple = 1)
    (hweightSum : ∑ atomIndex : Fin 6, (chartPointOfDesign crux.design).weight atomIndex = 1)
    (hcommute : (chartPointOfDesign crux.design).chart
        * chartMultiplierAssembly (chartArgmaxFamily (chartPointOfDesign crux.design)) multiplier
          tightDir
      = chartMultiplierAssembly (chartArgmaxFamily (chartPointOfDesign crux.design)) multiplier
          tightDir * (chartPointOfDesign crux.design).chart)
    (hfive : ((chartArgmaxFamily (chartPointOfDesign crux.design)).filter
      fun triple => 0 < multiplier triple).card = 5) :
    (Finset.univ.filter fun atomIndex : Fin 6 =>
        positiveDegree (chartArgmaxFamily (chartPointOfDesign crux.design)) multiplier
          atomIndex = 1).card = 0
      ∧ (Finset.univ.filter fun atomIndex : Fin 6 =>
        positiveDegree (chartArgmaxFamily (chartPointOfDesign crux.design)) multiplier
          atomIndex = 2).card = 3
      ∧ (Finset.univ.filter fun atomIndex : Fin 6 =>
        positiveDegree (chartArgmaxFamily (chartPointOfDesign crux.design)) multiplier
          atomIndex = 3).card = 3 := by
  classical
  have hcard3 : ∀ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
      triple.card = 3 := fun triple hmem =>
    ((mem_chartArgmaxFamily_iff (chartPointOfDesign crux.design) triple).mp hmem).1
  have hone := crux.one_le_positiveDegree htight hassembly hnonneg
  have hle3 := crux.positiveDegree_le_three_of_card_filter_pos_eq_five hsix htight hassembly
    hannihilator hnonneg hmulSum hweightSum hcommute hfive
  have hfourBound : ∀ atomIndex : Fin 6,
      positiveDegree (chartArgmaxFamily (chartPointOfDesign crux.design)) multiplier
        atomIndex ≤ 4 := by
    intro atomIndex
    have := hle3 atomIndex
    omega
  obtain ⟨hsplitCard, hsplitSum⟩ :=
    card_degree_split (chartArgmaxFamily (chartPointOfDesign crux.design)) multiplier hone
      hfourBound
  have hdegsum : ∑ atomIndex : Fin 6,
      positiveDegree (chartArgmaxFamily (chartPointOfDesign crux.design)) multiplier
        atomIndex = 15 := by
    rw [sum_positiveDegree_eq (chartArgmaxFamily (chartPointOfDesign crux.design)) multiplier
      hcard3, hfive]
  rw [hdegsum] at hsplitSum
  have hn4 : (Finset.univ.filter fun atomIndex : Fin 6 =>
      positiveDegree (chartArgmaxFamily (chartPointOfDesign crux.design)) multiplier
        atomIndex = 4).card = 0 := by
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro atomIndex _ hcontra
    have := hle3 atomIndex
    omega
  have hlaw := crux.two_mul_card_degree_one_add_card_degree_two_le_three hsix htight hassembly
    hannihilator hnonneg hmulSum hweightSum hcommute
  have hdual := crux.two_mul_card_degree_top_add_card_degree_next_le_three hsix htight hassembly
    hnonneg hcommute
  rw [hfive] at hdual
  have hd1 : (Finset.univ.filter fun atomIndex : Fin 6 =>
        positiveDegree (chartArgmaxFamily (chartPointOfDesign crux.design)) multiplier
          atomIndex + 1 = 5)
      = (Finset.univ.filter fun atomIndex : Fin 6 =>
        positiveDegree (chartArgmaxFamily (chartPointOfDesign crux.design)) multiplier
          atomIndex = 4) := Finset.filter_congr fun atomIndex _ => by omega
  have hd2 : (Finset.univ.filter fun atomIndex : Fin 6 =>
        positiveDegree (chartArgmaxFamily (chartPointOfDesign crux.design)) multiplier
          atomIndex + 2 = 5)
      = (Finset.univ.filter fun atomIndex : Fin 6 =>
        positiveDegree (chartArgmaxFamily (chartPointOfDesign crux.design)) multiplier
          atomIndex = 3) := Finset.filter_congr fun atomIndex _ => by omega
  rw [hd1, hd2, hn4] at hdual
  omega

/-- **EVERY ATOM OF A FIVE-BLOCK SUPPORT HAS DEGREE TWO OR THREE.** -/
theorem SixThreeCrux.positiveDegree_eq_two_or_eq_three_of_card_filter_pos_eq_five
    (hsix : (chartArgmaxFamily (chartPointOfDesign crux.design)).card = 6)
    (htight : ∀ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
      IsChartTightDirection (chartPointOfDesign crux.design).chart
        (chartPointOfDesign crux.design).weight
        (chartObjective (chartPointOfDesign crux.design)) triple (tightDir triple))
    (hassembly : ∀ atomIndex : Fin 6,
      ∑ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
        multiplier triple * tightDir triple atomIndex ^ 2 = (6 : ℝ)⁻¹)
    (hannihilator : ∀ direction : Fin 6 → ℝ, (∑ atomIndex : Fin 6, direction atomIndex = 0) →
      (∀ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
        ∑ atomIndex : Fin 6, direction atomIndex * tightDir triple atomIndex ^ 2 = 0) →
      direction = 0)
    (hnonneg : ∀ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
      0 ≤ multiplier triple)
    (hmulSum : ∑ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
      multiplier triple = 1)
    (hweightSum : ∑ atomIndex : Fin 6, (chartPointOfDesign crux.design).weight atomIndex = 1)
    (hcommute : (chartPointOfDesign crux.design).chart
        * chartMultiplierAssembly (chartArgmaxFamily (chartPointOfDesign crux.design)) multiplier
          tightDir
      = chartMultiplierAssembly (chartArgmaxFamily (chartPointOfDesign crux.design)) multiplier
          tightDir * (chartPointOfDesign crux.design).chart)
    (hfive : ((chartArgmaxFamily (chartPointOfDesign crux.design)).filter
      fun triple => 0 < multiplier triple).card = 5)
    (atomIndex : Fin 6) :
    positiveDegree (chartArgmaxFamily (chartPointOfDesign crux.design)) multiplier atomIndex = 2
      ∨ positiveDegree (chartArgmaxFamily (chartPointOfDesign crux.design)) multiplier
        atomIndex = 3 := by
  classical
  obtain ⟨hn1, -, -⟩ := crux.card_degree_of_card_filter_pos_eq_five hsix htight hassembly
    hannihilator hnonneg hmulSum hweightSum hcommute hfive
  have hone := crux.one_le_positiveDegree htight hassembly hnonneg atomIndex
  have hle3 := crux.positiveDegree_le_three_of_card_filter_pos_eq_five hsix htight hassembly
    hannihilator hnonneg hmulSum hweightSum hcommute hfive atomIndex
  have hcases : positiveDegree (chartArgmaxFamily (chartPointOfDesign crux.design)) multiplier
        atomIndex = 1
      ∨ positiveDegree (chartArgmaxFamily (chartPointOfDesign crux.design)) multiplier
        atomIndex = 2
      ∨ positiveDegree (chartArgmaxFamily (chartPointOfDesign crux.design)) multiplier
        atomIndex = 3 := by omega
  rcases hcases with hone' | htwo | hthree
  · exfalso
    have hmem : atomIndex ∈ Finset.univ.filter fun index : Fin 6 =>
        positiveDegree (chartArgmaxFamily (chartPointOfDesign crux.design)) multiplier
          index = 1 := Finset.mem_filter.mpr ⟨Finset.mem_univ atomIndex, hone'⟩
    rw [Finset.card_eq_zero] at hn1
    rw [hn1] at hmem
    exact absurd hmem (Finset.notMem_empty atomIndex)
  · exact Or.inl htwo
  · exact Or.inr hthree


/-! ## The positive blocks do not split the atoms -/

/-- **THE POSITIVE BLOCKS DO NOT SPLIT THE ATOMS.**  If every positive block lies inside a set
of atoms or inside the complement of that set, the set is empty or it is the whole set of atoms.

Every atom lies in a positive block (`Gtz.exists_pos_multiplier_mem`).  So a nonempty part that
no positive block crosses holds a whole triple, and the part has at least three atoms.  The
complement has at least three atoms for the same reason, so each part has exactly three.  A
triple inside a part of three atoms IS the part, so the positive blocks number two at most.
That contradicts the landed floor of five.  The argument uses no geometry and no span. -/
theorem SixThreeCrux.eq_empty_or_eq_univ_of_positive_blocks_split
    (hsix : (chartArgmaxFamily (chartPointOfDesign crux.design)).card = 6)
    (htight : ∀ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
      IsChartTightDirection (chartPointOfDesign crux.design).chart
        (chartPointOfDesign crux.design).weight
        (chartObjective (chartPointOfDesign crux.design)) triple (tightDir triple))
    (hassembly : ∀ atomIndex : Fin 6,
      ∑ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
        multiplier triple * tightDir triple atomIndex ^ 2 = (6 : ℝ)⁻¹)
    (hannihilator : ∀ direction : Fin 6 → ℝ, (∑ atomIndex : Fin 6, direction atomIndex = 0) →
      (∀ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
        ∑ atomIndex : Fin 6, direction atomIndex * tightDir triple atomIndex ^ 2 = 0) →
      direction = 0)
    (hnonneg : ∀ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
      0 ≤ multiplier triple)
    (hmulSum : ∑ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
      multiplier triple = 1)
    (hweightSum : ∑ atomIndex : Fin 6, (chartPointOfDesign crux.design).weight atomIndex = 1)
    (hcommute : (chartPointOfDesign crux.design).chart
        * chartMultiplierAssembly (chartArgmaxFamily (chartPointOfDesign crux.design)) multiplier
          tightDir
      = chartMultiplierAssembly (chartArgmaxFamily (chartPointOfDesign crux.design)) multiplier
          tightDir * (chartPointOfDesign crux.design).chart)
    {part : Finset (Fin 6)}
    (hsplit : ∀ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
      0 < multiplier triple → triple ⊆ part ∨ triple ⊆ partᶜ) :
    part = ∅ ∨ part = Finset.univ := by
  classical
  rcases Finset.eq_empty_or_nonempty part with hpe | hpne
  · exact Or.inl hpe
  rcases Finset.eq_empty_or_nonempty (partᶜ) with hce | hcne
  · refine Or.inr ?_
    rw [← compl_compl part, hce, Finset.compl_empty]
  exfalso
  have hin : ∀ atomIndex : Fin 6,
      ∃ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
        0 < multiplier triple ∧ atomIndex ∈ triple := fun atomIndex =>
    exists_pos_multiplier_mem (chartPointOfDesign crux.design) htight hassembly hnonneg atomIndex
  obtain ⟨inside, hinside⟩ := hpne
  obtain ⟨blockIn, hblockInMem, hblockInPos, hblockInAtom⟩ := hin inside
  have hblockInSub : blockIn ⊆ part := by
    rcases hsplit blockIn hblockInMem hblockInPos with hsub | hsub
    · exact hsub
    · exact absurd hinside (Finset.mem_compl.mp (hsub hblockInAtom))
  have hblockInCard : blockIn.card = 3 :=
    ((mem_chartArgmaxFamily_iff (chartPointOfDesign crux.design) blockIn).mp hblockInMem).1
  have hpartThree : 3 ≤ part.card := by
    have hle := Finset.card_le_card hblockInSub
    rw [hblockInCard] at hle
    exact hle
  obtain ⟨outside, houtside⟩ := hcne
  obtain ⟨blockOut, hblockOutMem, hblockOutPos, hblockOutAtom⟩ := hin outside
  have hblockOutSub : blockOut ⊆ partᶜ := by
    rcases hsplit blockOut hblockOutMem hblockOutPos with hsub | hsub
    · exact absurd (hsub hblockOutAtom) (Finset.mem_compl.mp houtside)
    · exact hsub
  have hblockOutCard : blockOut.card = 3 :=
    ((mem_chartArgmaxFamily_iff (chartPointOfDesign crux.design) blockOut).mp hblockOutMem).1
  have hcomplThree : 3 ≤ partᶜ.card := by
    have hle := Finset.card_le_card hblockOutSub
    rw [hblockOutCard] at hle
    exact hle
  have hsum : part.card + partᶜ.card = 6 := by
    rw [Finset.card_add_card_compl]
    simp
  have hpartCard : part.card = 3 := by omega
  have hcomplCard : partᶜ.card = 3 := by omega
  have hsubPair : (chartArgmaxFamily (chartPointOfDesign crux.design)).filter
      (fun triple => 0 < multiplier triple)
      ⊆ ({part, partᶜ} : Finset (Finset (Fin 6))) := by
    intro triple hmem
    rw [Finset.mem_filter] at hmem
    have h3 : triple.card = 3 :=
      ((mem_chartArgmaxFamily_iff (chartPointOfDesign crux.design) triple).mp hmem.1).1
    rcases hsplit triple hmem.1 hmem.2 with hsub | hsub
    · have heq : triple = part := Finset.eq_of_subset_of_card_le hsub (by omega)
      simp [heq]
    · have heq : triple = partᶜ := Finset.eq_of_subset_of_card_le hsub (by omega)
      simp [heq]
  have hpairCard : ({part, partᶜ} : Finset (Finset (Fin 6))).card ≤ 2 := by
    refine le_trans (Finset.card_insert_le _ _) ?_
    simp
  have hle2 : ((chartArgmaxFamily (chartPointOfDesign crux.design)).filter
      fun triple => 0 < multiplier triple).card ≤ 2 :=
    le_trans (Finset.card_le_card hsubPair) hpairCard
  have hfive := crux.five_le_card_filter_pos_multiplier hsix htight hassembly hannihilator
    hnonneg hmulSum hweightSum hcommute
  omega

/-- **THE PAIR GRAPH OF THE POSITIVE BLOCKS IS CONNECTED.**  For every set of atoms that is
nonempty and has a nonempty complement, a positive block meets the set and its complement.  So
no cut of the six atoms separates the positive blocks. -/
theorem SixThreeCrux.exists_positive_block_crossing
    (hsix : (chartArgmaxFamily (chartPointOfDesign crux.design)).card = 6)
    (htight : ∀ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
      IsChartTightDirection (chartPointOfDesign crux.design).chart
        (chartPointOfDesign crux.design).weight
        (chartObjective (chartPointOfDesign crux.design)) triple (tightDir triple))
    (hassembly : ∀ atomIndex : Fin 6,
      ∑ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
        multiplier triple * tightDir triple atomIndex ^ 2 = (6 : ℝ)⁻¹)
    (hannihilator : ∀ direction : Fin 6 → ℝ, (∑ atomIndex : Fin 6, direction atomIndex = 0) →
      (∀ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
        ∑ atomIndex : Fin 6, direction atomIndex * tightDir triple atomIndex ^ 2 = 0) →
      direction = 0)
    (hnonneg : ∀ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
      0 ≤ multiplier triple)
    (hmulSum : ∑ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
      multiplier triple = 1)
    (hweightSum : ∑ atomIndex : Fin 6, (chartPointOfDesign crux.design).weight atomIndex = 1)
    (hcommute : (chartPointOfDesign crux.design).chart
        * chartMultiplierAssembly (chartArgmaxFamily (chartPointOfDesign crux.design)) multiplier
          tightDir
      = chartMultiplierAssembly (chartArgmaxFamily (chartPointOfDesign crux.design)) multiplier
          tightDir * (chartPointOfDesign crux.design).chart)
    {part : Finset (Fin 6)} (hpart : part.Nonempty) (hcompl : partᶜ.Nonempty) :
    ∃ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design), 0 < multiplier triple
      ∧ (∃ atomIndex ∈ triple, atomIndex ∈ part)
      ∧ ∃ atomIndex ∈ triple, atomIndex ∉ part := by
  classical
  by_contra hcon
  have hsplit : ∀ triple ∈ chartArgmaxFamily (chartPointOfDesign crux.design),
      0 < multiplier triple → triple ⊆ part ∨ triple ⊆ partᶜ := by
    intro triple hmem hpos
    by_cases hmeet : ∃ atomIndex ∈ triple, atomIndex ∈ part
    · refine Or.inl fun atomIndex hatom => ?_
      by_contra hout
      exact hcon ⟨triple, hmem, hpos, hmeet, atomIndex, hatom, hout⟩
    · refine Or.inr fun atomIndex hatom => ?_
      rw [Finset.mem_compl]
      intro hin
      exact hmeet ⟨atomIndex, hatom, hin⟩
  rcases crux.eq_empty_or_eq_univ_of_positive_blocks_split hsix htight hassembly hannihilator
    hnonneg hmulSum hweightSum hcommute hsplit with hempty | huniv
  · exact absurd hempty (Finset.nonempty_iff_ne_empty.mp hpart)
  · rw [huniv, Finset.compl_univ] at hcompl
    simp at hcompl

end Flip

end Gtz
