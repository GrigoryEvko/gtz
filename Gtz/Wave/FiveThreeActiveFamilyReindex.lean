/-
# Reindex the primitive five-three active family by `Fin 8`

The ten triples of `Fin 5` are already indexed by `Gtz.tripleIndex`.  In the
canonical `(0)(12)(34)` bracket pattern, exactly `012` and `034` are dependent.
The remaining eight triples are therefore exactly the chart active family of
a primitive `(5,3)` tie.
-/
import Gtz.Wave.FiveThreeMultiplierRescaling
import Gtz.Wave.FiveThreeTieChartStationarity
import Gtz.Wave.UnitAtomFunnelClosure

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 20000

namespace Gtz

open Matrix

/-- The eight independent triples in canonical order. -/
def fiveThreeActiveTriple : Fin 8 → Finset (Fin 5) :=
  ![{0,1,3}, {0,1,4}, {0,2,3}, {0,2,4},
    {1,2,3}, {1,2,4}, {1,3,4}, {2,3,4}]

theorem fiveThreeActiveTriple_injective : Function.Injective fiveThreeActiveTriple := by
  decide

/-- Relabel one canonical active triple. -/
def relabeledFiveThreeActiveTriple (relabel : Equiv.Perm (Fin 5))
    (active : Fin 8) : Finset (Fin 5) :=
  (fiveThreeActiveTriple active).map relabel.toEmbedding

theorem relabeledFiveThreeActiveTriple_injective (relabel : Equiv.Perm (Fin 5)) :
    Function.Injective (relabeledFiveThreeActiveTriple relabel) := by
  intro first second heq
  apply fiveThreeActiveTriple_injective
  ext label
  have hmem := congrArg
    (fun selected : Finset (Fin 5) => relabel label ∈ selected) heq
  simpa [relabeledFiveThreeActiveTriple] using hmem

/-- The eight relabeled triples as a finite family. -/
def relabeledFiveThreeActiveFamily (relabel : Equiv.Perm (Fin 5)) :
    Finset (Finset (Fin 5)) :=
  Finset.univ.image (relabeledFiveThreeActiveTriple relabel)

/-- Membership in the relabeled family is exactly an indexed triple. -/
theorem mem_relabeledFiveThreeActiveFamily_iff
    (relabel : Equiv.Perm (Fin 5)) (selected : Finset (Fin 5)) :
    selected ∈ relabeledFiveThreeActiveFamily relabel
      ↔ ∃ active : Fin 8, relabeledFiveThreeActiveTriple relabel active = selected := by
  simp [relabeledFiveThreeActiveFamily]

/-- **THE PRIMITIVE TIE'S ACTIVE FAMILY IS EXACTLY THE EIGHT RELABELED
TRIPLES.** -/
theorem chartArgmaxFamily_eq_relabeledFiveThreeActiveFamily
    (design : WeightedDesign 5 3) (htie : IsTie design)
    (hprimitive : IsPrimitiveDesign design)
    (relabel : Equiv.Perm (Fin 5))
    (pattern : CanonicalFiveThreeBracketPattern design relabel) :
    chartArgmaxFamily (chartPointOfDesign design)
      = relabeledFiveThreeActiveFamily relabel := by
  ext selected
  constructor
  · intro hactive
    have hcard : selected.card = 3 :=
      ((mem_chartArgmaxFamily_iff (chartPointOfDesign design) selected).mp hactive).1
    let pulled := selected.map relabel.symm.toEmbedding
    have hcardPulled : pulled.card = 3 := by
      change (selected.map relabel.symm.toEmbedding).card = 3
      rw [Finset.card_map, hcard]
    obtain ⟨index, hindex⟩ := exists_tripleIndex_eq hcardPulled
    have hback : pulled.map relabel.toEmbedding = selected := by
      ext label
      simp [pulled]
    have hselected : (tripleIndex index).map relabel.toEmbedding = selected := by
      rw [hindex, hback]
    fin_cases index
    · rw [← hselected] at hactive ⊢
      have hfree :=
        (mem_chartArgmaxFamily_iff_tripleBracket_ne_zero_fiveThree
          design htie hprimitive
          (relabel.injective.ne (by decide : (0 : Fin 5) ≠ 1))
          (relabel.injective.ne (by decide : (0 : Fin 5) ≠ 2))
          (relabel.injective.ne (by decide : (1 : Fin 5) ≠ 2))).mp
            (by simpa [tripleIndex] using hactive)
      exact False.elim (hfree pattern.dep012)
    · rw [← hselected]
      exact (mem_relabeledFiveThreeActiveFamily_iff relabel _).mpr
        ⟨0, by simp [relabeledFiveThreeActiveTriple, fiveThreeActiveTriple,
          tripleIndex]⟩
    · rw [← hselected]
      exact (mem_relabeledFiveThreeActiveFamily_iff relabel _).mpr
        ⟨1, by simp [relabeledFiveThreeActiveTriple, fiveThreeActiveTriple,
          tripleIndex]⟩
    · rw [← hselected]
      exact (mem_relabeledFiveThreeActiveFamily_iff relabel _).mpr
        ⟨2, by simp [relabeledFiveThreeActiveTriple, fiveThreeActiveTriple,
          tripleIndex]⟩
    · rw [← hselected]
      exact (mem_relabeledFiveThreeActiveFamily_iff relabel _).mpr
        ⟨3, by simp [relabeledFiveThreeActiveTriple, fiveThreeActiveTriple,
          tripleIndex]⟩
    · rw [← hselected] at hactive ⊢
      have hfree :=
        (mem_chartArgmaxFamily_iff_tripleBracket_ne_zero_fiveThree
          design htie hprimitive
          (relabel.injective.ne (by decide : (0 : Fin 5) ≠ 3))
          (relabel.injective.ne (by decide : (0 : Fin 5) ≠ 4))
          (relabel.injective.ne (by decide : (3 : Fin 5) ≠ 4))).mp
            (by simpa [tripleIndex] using hactive)
      exact False.elim (hfree pattern.dep034)
    · rw [← hselected]
      exact (mem_relabeledFiveThreeActiveFamily_iff relabel _).mpr
        ⟨4, by simp [relabeledFiveThreeActiveTriple, fiveThreeActiveTriple,
          tripleIndex]⟩
    · rw [← hselected]
      exact (mem_relabeledFiveThreeActiveFamily_iff relabel _).mpr
        ⟨5, by simp [relabeledFiveThreeActiveTriple, fiveThreeActiveTriple,
          tripleIndex]⟩
    · rw [← hselected]
      exact (mem_relabeledFiveThreeActiveFamily_iff relabel _).mpr
        ⟨6, by simp [relabeledFiveThreeActiveTriple, fiveThreeActiveTriple,
          tripleIndex]⟩
    · rw [← hselected]
      exact (mem_relabeledFiveThreeActiveFamily_iff relabel _).mpr
        ⟨7, by simp [relabeledFiveThreeActiveTriple, fiveThreeActiveTriple,
          tripleIndex]⟩
  · intro hmember
    obtain ⟨active, rfl⟩ :=
      (mem_relabeledFiveThreeActiveFamily_iff relabel selected).mp hmember
    fin_cases active
    · simpa [relabeledFiveThreeActiveTriple, fiveThreeActiveTriple] using
        (mem_chartArgmaxFamily_iff_tripleBracket_ne_zero_fiveThree
          design htie hprimitive
          (relabel.injective.ne (by decide : (0 : Fin 5) ≠ 1))
          (relabel.injective.ne (by decide : (0 : Fin 5) ≠ 3))
          (relabel.injective.ne (by decide : (1 : Fin 5) ≠ 3))).mpr pattern.free013
    · simpa [relabeledFiveThreeActiveTriple, fiveThreeActiveTriple] using
        (mem_chartArgmaxFamily_iff_tripleBracket_ne_zero_fiveThree
          design htie hprimitive
          (relabel.injective.ne (by decide : (0 : Fin 5) ≠ 1))
          (relabel.injective.ne (by decide : (0 : Fin 5) ≠ 4))
          (relabel.injective.ne (by decide : (1 : Fin 5) ≠ 4))).mpr pattern.free014
    · simpa [relabeledFiveThreeActiveTriple, fiveThreeActiveTriple] using
        (mem_chartArgmaxFamily_iff_tripleBracket_ne_zero_fiveThree
          design htie hprimitive
          (relabel.injective.ne (by decide : (0 : Fin 5) ≠ 2))
          (relabel.injective.ne (by decide : (0 : Fin 5) ≠ 3))
          (relabel.injective.ne (by decide : (2 : Fin 5) ≠ 3))).mpr pattern.free023
    · simpa [relabeledFiveThreeActiveTriple, fiveThreeActiveTriple] using
        (mem_chartArgmaxFamily_iff_tripleBracket_ne_zero_fiveThree
          design htie hprimitive
          (relabel.injective.ne (by decide : (0 : Fin 5) ≠ 2))
          (relabel.injective.ne (by decide : (0 : Fin 5) ≠ 4))
          (relabel.injective.ne (by decide : (2 : Fin 5) ≠ 4))).mpr pattern.free024
    · simpa [relabeledFiveThreeActiveTriple, fiveThreeActiveTriple] using
        (mem_chartArgmaxFamily_iff_tripleBracket_ne_zero_fiveThree
          design htie hprimitive
          (relabel.injective.ne (by decide : (1 : Fin 5) ≠ 2))
          (relabel.injective.ne (by decide : (1 : Fin 5) ≠ 3))
          (relabel.injective.ne (by decide : (2 : Fin 5) ≠ 3))).mpr pattern.free123
    · simpa [relabeledFiveThreeActiveTriple, fiveThreeActiveTriple] using
        (mem_chartArgmaxFamily_iff_tripleBracket_ne_zero_fiveThree
          design htie hprimitive
          (relabel.injective.ne (by decide : (1 : Fin 5) ≠ 2))
          (relabel.injective.ne (by decide : (1 : Fin 5) ≠ 4))
          (relabel.injective.ne (by decide : (2 : Fin 5) ≠ 4))).mpr pattern.free124
    · simpa [relabeledFiveThreeActiveTriple, fiveThreeActiveTriple] using
        (mem_chartArgmaxFamily_iff_tripleBracket_ne_zero_fiveThree
          design htie hprimitive
          (relabel.injective.ne (by decide : (1 : Fin 5) ≠ 3))
          (relabel.injective.ne (by decide : (1 : Fin 5) ≠ 4))
          (relabel.injective.ne (by decide : (3 : Fin 5) ≠ 4))).mpr pattern.free134
    · simpa [relabeledFiveThreeActiveTriple, fiveThreeActiveTriple] using
        (mem_chartArgmaxFamily_iff_tripleBracket_ne_zero_fiveThree
          design htie hprimitive
          (relabel.injective.ne (by decide : (2 : Fin 5) ≠ 3))
          (relabel.injective.ne (by decide : (2 : Fin 5) ≠ 4))
          (relabel.injective.ne (by decide : (3 : Fin 5) ≠ 4))).mpr pattern.free234

/-- The unique `Fin 8` index of a member of the relabeled active family. -/
noncomputable def relabeledFiveThreeActiveIndex
    (relabel : Equiv.Perm (Fin 5)) (selected : Finset (Fin 5))
    (hselected : selected ∈ relabeledFiveThreeActiveFamily relabel) : Fin 8 :=
  Classical.choose ((mem_relabeledFiveThreeActiveFamily_iff relabel selected).mp hselected)

theorem relabeledFiveThreeActiveIndex_spec
    (relabel : Equiv.Perm (Fin 5)) (selected : Finset (Fin 5))
    (hselected : selected ∈ relabeledFiveThreeActiveFamily relabel) :
    relabeledFiveThreeActiveTriple relabel
        (relabeledFiveThreeActiveIndex relabel selected hselected) = selected :=
  Classical.choose_spec ((mem_relabeledFiveThreeActiveFamily_iff relabel selected).mp hselected)

/-- The eight canonical polynomial rows, indexed in active-family order. -/
noncomputable def fiveThreeCanonicalNullRow
    {design : WeightedDesign 5 3} {dual : NaimarkDual design 2}
    {frame : SharpFrame dual} {relabel : Equiv.Perm (Fin 5)}
    (data : FiveThreeExplicitTightRowsData design dual frame relabel) :
    Fin 8 → Fin 5 → ℝ :=
  ![selectionNull013 data.a data.b data.g,
    selectionNull014 data.a data.b data.g,
    selectionNull023 data.a data.b data.g,
    selectionNull024 data.a data.b data.g,
    selectionNull123 data.a data.b data.g,
    selectionNull124 data.a data.b data.g,
    selectionNull134 data.a data.b data.g,
    selectionNull234 data.a data.b data.g]

/-- The eight unnormalized primal rows. -/
noncomputable def fiveThreeExplicitRawRow
    {design : WeightedDesign 5 3} {dual : NaimarkDual design 2}
    {frame : SharpFrame dual} {relabel : Equiv.Perm (Fin 5)}
    (data : FiveThreeExplicitTightRowsData design dual frame relabel) :
    Fin 8 → Fin 5 → ℝ :=
  fun active => selectionRawTightRow
    (naimarkSharpDesign frame (by norm_num)) relabel
    data.signBeta data.signGamma data.betaMemberSign data.gammaMemberSign
    (fiveThreeCanonicalNullRow data active)

/-- The corresponding normalized tight rows. -/
noncomputable def fiveThreeExplicitTightRow
    {design : WeightedDesign 5 3} {dual : NaimarkDual design 2}
    {frame : SharpFrame dual} {relabel : Equiv.Perm (Fin 5)}
    (data : FiveThreeExplicitTightRowsData design dual frame relabel) :
    Fin 8 → Fin 5 → ℝ :=
  fun active => normalizedDirection (fiveThreeExplicitRawRow data active)

/-- Every indexed explicit row is tight on its indexed active triple. -/
theorem fiveThreeExplicitTightRow_isTight
    {design : WeightedDesign 5 3} {dual : NaimarkDual design 2}
    {frame : SharpFrame dual} {relabel : Equiv.Perm (Fin 5)}
    (data : FiveThreeExplicitTightRowsData design dual frame relabel)
    (active : Fin 8) :
    IsChartTightDirection (projectionOfDesign design) design.weight 0
      (relabeledFiveThreeActiveTriple relabel active)
      (fiveThreeExplicitTightRow data active) := by
  fin_cases active
  · simpa [relabeledFiveThreeActiveTriple, fiveThreeActiveTriple,
      fiveThreeExplicitTightRow, fiveThreeExplicitRawRow,
      fiveThreeCanonicalNullRow, selectionRawTightRow,
      selectionExplicitTightRow] using data.tight013
  · simpa [relabeledFiveThreeActiveTriple, fiveThreeActiveTriple,
      fiveThreeExplicitTightRow, fiveThreeExplicitRawRow,
      fiveThreeCanonicalNullRow, selectionRawTightRow,
      selectionExplicitTightRow] using data.tight014
  · simpa [relabeledFiveThreeActiveTriple, fiveThreeActiveTriple,
      fiveThreeExplicitTightRow, fiveThreeExplicitRawRow,
      fiveThreeCanonicalNullRow, selectionRawTightRow,
      selectionExplicitTightRow] using data.tight023
  · simpa [relabeledFiveThreeActiveTriple, fiveThreeActiveTriple,
      fiveThreeExplicitTightRow, fiveThreeExplicitRawRow,
      fiveThreeCanonicalNullRow, selectionRawTightRow,
      selectionExplicitTightRow] using data.tight024
  · simpa [relabeledFiveThreeActiveTriple, fiveThreeActiveTriple,
      fiveThreeExplicitTightRow, fiveThreeExplicitRawRow,
      fiveThreeCanonicalNullRow, selectionRawTightRow,
      selectionExplicitTightRow] using data.tight123
  · simpa [relabeledFiveThreeActiveTriple, fiveThreeActiveTriple,
      fiveThreeExplicitTightRow, fiveThreeExplicitRawRow,
      fiveThreeCanonicalNullRow, selectionRawTightRow,
      selectionExplicitTightRow] using data.tight124
  · simpa [relabeledFiveThreeActiveTriple, fiveThreeActiveTriple,
      fiveThreeExplicitTightRow, fiveThreeExplicitRawRow,
      fiveThreeCanonicalNullRow, selectionRawTightRow,
      selectionExplicitTightRow] using data.tight134
  · simpa [relabeledFiveThreeActiveTriple, fiveThreeActiveTriple,
      fiveThreeExplicitTightRow, fiveThreeExplicitRawRow,
      fiveThreeCanonicalNullRow, selectionRawTightRow,
      selectionExplicitTightRow] using data.tight234

/-- Extend the indexed explicit rows by zero outside the active family. -/
noncomputable def fiveThreeExplicitTightSelection
    {design : WeightedDesign 5 3} {dual : NaimarkDual design 2}
    {frame : SharpFrame dual} {relabel : Equiv.Perm (Fin 5)}
    (data : FiveThreeExplicitTightRowsData design dual frame relabel) :
    Finset (Fin 5) → Fin 5 → ℝ :=
  fun selected => if hselected : selected ∈ relabeledFiveThreeActiveFamily relabel then
    fiveThreeExplicitTightRow data
      (relabeledFiveThreeActiveIndex relabel selected hselected)
  else 0

theorem fiveThreeExplicitTightSelection_apply_active
    {design : WeightedDesign 5 3} {dual : NaimarkDual design 2}
    {frame : SharpFrame dual} {relabel : Equiv.Perm (Fin 5)}
    (data : FiveThreeExplicitTightRowsData design dual frame relabel)
    (active : Fin 8) :
    fiveThreeExplicitTightSelection data
        (relabeledFiveThreeActiveTriple relabel active)
      = fiveThreeExplicitTightRow data active := by
  have hmem : relabeledFiveThreeActiveTriple relabel active
      ∈ relabeledFiveThreeActiveFamily relabel := by
    exact (mem_relabeledFiveThreeActiveFamily_iff relabel _).mpr ⟨active, rfl⟩
  rw [fiveThreeExplicitTightSelection, dite_eq_left hmem]
  congr 1
  apply relabeledFiveThreeActiveTriple_injective relabel
  exact relabeledFiveThreeActiveIndex_spec relabel _ hmem

/-- The extended selection is tight at every active block. -/
theorem fiveThreeExplicitTightSelection_isTight
    (design : WeightedDesign 5 3) (htie : IsTie design)
    (hprimitive : IsPrimitiveDesign design)
    (dual : NaimarkDual design 2) (frame : SharpFrame dual)
    (relabel : Equiv.Perm (Fin 5))
    (pattern : CanonicalFiveThreeBracketPattern design relabel)
    (data : FiveThreeExplicitTightRowsData design dual frame relabel) :
    ∀ selected ∈ chartArgmaxFamily (chartPointOfDesign design),
      IsChartTightDirection (projectionOfDesign design) design.weight 0 selected
        (fiveThreeExplicitTightSelection data selected) := by
  intro selected hselected
  have hfamily := chartArgmaxFamily_eq_relabeledFiveThreeActiveFamily
    design htie hprimitive relabel pattern
  have hmem : selected ∈ relabeledFiveThreeActiveFamily relabel := by
    rwa [← hfamily]
  obtain ⟨active, hactive⟩ :=
    (mem_relabeledFiveThreeActiveFamily_iff relabel selected).mp hmem
  rw [← hactive, fiveThreeExplicitTightSelection_apply_active]
  exact fiveThreeExplicitTightRow_isTight data active

/-- **STRONG STATIONARITY BALANCES THE EXPLICIT EIGHT-ROW SELECTION.** -/
theorem exists_multiplier_explicitFiveThreeTightSelection
    (design : WeightedDesign 5 3) (htie : IsTie design)
    (hprimitive : IsPrimitiveDesign design)
    (dual : NaimarkDual design 2) (frame : SharpFrame dual)
    (relabel : Equiv.Perm (Fin 5))
    (pattern : CanonicalFiveThreeBracketPattern design relabel)
    (data : FiveThreeExplicitTightRowsData design dual frame relabel) :
    ∃ multiplier : Finset (Fin 5) → ℝ,
      IsChartStationaryData 3 (projectionOfDesign design) design.weight 0
        (chartArgmaxFamily (chartPointOfDesign design))
        (id : Finset (Fin 5) → Finset (Fin 5)) multiplier
        (fiveThreeExplicitTightSelection data) := by
  have hstrong := isChartStrongStationaryData_of_isTie_fiveThree design htie
  have hobjective : chartObjective (chartPointOfDesign design) = 0 :=
    chartObjective_eq_zero_of_isTie design htie
  rw [hobjective] at hstrong
  exact exists_multiplier_isChartStationaryData_of_isChartStrongStationaryData
    hstrong (fiveThreeExplicitTightSelection data)
      (fiveThreeExplicitTightSelection_isTight
        design htie hprimitive dual frame relabel pattern data)

/-- Reindex any finite stationary datum by an injective full enumeration of
its active family. -/
theorem isChartStationaryData_univReindex
    {size rank count : ℕ} {activeIndex : Type*}
    [DecidableEq activeIndex]
    {projection : Matrix (Fin size) (Fin size) ℝ}
    {weight : Fin size → ℝ} {value : ℝ}
    {activeSet : Finset activeIndex}
    {activeSubset : activeIndex → Finset (Fin size)}
    {activeWeight : activeIndex → ℝ}
    {tightDir : activeIndex → Fin size → ℝ}
    (hdata : IsChartStationaryData rank projection weight value activeSet
      activeSubset activeWeight tightDir)
    (label : Fin count → activeIndex) (hinjective : Function.Injective label)
    (hactiveSet : activeSet = Finset.univ.image label) :
    IsChartStationaryData rank projection weight value
      (Finset.univ : Finset (Fin count))
      (fun index => activeSubset (label index))
      (fun index => activeWeight (label index))
      (fun index => tightDir (label index)) := by
  have hlabelMem : ∀ index : Fin count, label index ∈ activeSet := by
    intro index
    rw [hactiveSet]
    exact Finset.mem_image.mpr ⟨index, Finset.mem_univ _, rfl⟩
  have hassembly : chartMultiplierAssembly (Finset.univ : Finset (Fin count))
        (fun index => activeWeight (label index))
        (fun index => tightDir (label index))
      = chartMultiplierAssembly activeSet activeWeight tightDir := by
    rw [chartMultiplierAssembly, chartMultiplierAssembly, hactiveSet]
    rw [Finset.sum_image (fun left _ right _ heq => hinjective heq)]
  refine
    { isSymmetric := hdata.isSymmetric
      isIdempotent := hdata.isIdempotent
      hasTraceRank := hdata.hasTraceRank
      weight_pos := hdata.weight_pos
      weight_sum_one := hdata.weight_sum_one
      activeWeight_nonneg := ?_
      activeWeight_sum_one := ?_
      activeSubset_card := ?_
      tightDir_unit := ?_
      tightDir_support := ?_
      tightDir_isTight := ?_
      assembly_diagonal := ?_
      assembly_commutes := ?_ }
  · intro index _
    exact hdata.activeWeight_nonneg (label index) (hlabelMem index)
  · have hsum := hdata.activeWeight_sum_one
    rw [hactiveSet] at hsum
    rw [Finset.sum_image (fun left _ right _ heq => hinjective heq)] at hsum
    simpa using hsum
  · intro index _
    exact hdata.activeSubset_card (label index) (hlabelMem index)
  · intro index _
    exact hdata.tightDir_unit (label index) (hlabelMem index)
  · intro index _
    exact hdata.tightDir_support (label index) (hlabelMem index)
  · intro index _
    exact hdata.tightDir_isTight (label index) (hlabelMem index)
  · intro atomIndex
    rw [hassembly]
    exact hdata.assembly_diagonal atomIndex
  · rw [hassembly]
    exact hdata.assembly_commutes

/-- **THE EXPLICIT FIVE-THREE STATIONARY DATUM, REINDEXED BY `Fin 8`.** -/
theorem exists_finEight_stationary_explicitFiveThreeRows
    (design : WeightedDesign 5 3) (htie : IsTie design)
    (hprimitive : IsPrimitiveDesign design)
    (dual : NaimarkDual design 2) (frame : SharpFrame dual)
    (relabel : Equiv.Perm (Fin 5))
    (pattern : CanonicalFiveThreeBracketPattern design relabel)
    (data : FiveThreeExplicitTightRowsData design dual frame relabel) :
    ∃ multiplier : Fin 8 → ℝ,
      IsChartStationaryData 3 (projectionOfDesign design) design.weight 0
        (Finset.univ : Finset (Fin 8))
        (relabeledFiveThreeActiveTriple relabel) multiplier
        (fiveThreeExplicitTightRow data) := by
  obtain ⟨multiplier, hdata⟩ :=
    exists_multiplier_explicitFiveThreeTightSelection
      design htie hprimitive dual frame relabel pattern data
  have hfamily := chartArgmaxFamily_eq_relabeledFiveThreeActiveFamily
    design htie hprimitive relabel pattern
  have hreindexed := isChartStationaryData_univReindex hdata
    (relabeledFiveThreeActiveTriple relabel)
    (relabeledFiveThreeActiveTriple_injective relabel)
    (by simpa [relabeledFiveThreeActiveFamily] using hfamily)
  refine ⟨fun active => multiplier (relabeledFiveThreeActiveTriple relabel active), ?_⟩
  simpa only [id_eq, fiveThreeExplicitTightSelection_apply_active] using hreindexed

end Gtz
