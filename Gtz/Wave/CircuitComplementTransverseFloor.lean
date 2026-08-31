import Gtz.Wave.InadmissiblePairSeparation

/-!
# The transverse floor of a circuit complement

A weak dominator reads every direction with total energy at least the direction
norm.  When two of its three atoms are orthogonal to the probe, the third atom
carries the whole floor: it stands at height one above the plane of the other
two.  This module turns that height law into a floor for a DIFFERENT triple.

The configuration is the `K4` circuit incidence of
`primitiveTie_enemy_or_partialShell_or_kFourIncidence`.  A pair `{left, right}`
carries one circuit atom `inPlane` in its own plane, and two completions
`{left, right, firstOut}` and `{left, right, secondOut}` that dominate.  The
normal of the pair plane then reads the circuit atom as zero and each of the two
outside atoms with squared reading at least the squared norm.  Hence the triple
`{inPlane, firstOut, secondOut}`, which is the COMPLEMENT of `{left, right}` in
the six labels of the incidence, has gap form at least the squared norm along
that normal.

At the full `K4` incidence this applies to all three pairs of the dominating
triple, so the complement triple of the incidence is strictly positive along
three independent directions.  Positivity of a symmetric form on three
independent directions does not make it positive definite, so this is a floor
and not yet a kill.
-/

namespace Gtz

open Matrix Finset

variable {m : ℕ}

/-! ## 1. The gap form of a triple at an arbitrary probe -/

/-- The gap form of a three-label subset expands into three squared readings
less the squared norm of the probe. -/
theorem gap_form_triple (D : WeightedDesign m 3) {first second third : Fin m}
    (hfs : first ≠ second) (hft : first ≠ third) (hst : second ≠ third)
    (probe : Fin 3 → ℝ) :
    probe ⬝ᵥ ((subsetSum D {first, second, third} - 1) *ᵥ probe)
      = (D.atom first ⬝ᵥ probe) ^ 2 + (D.atom second ⬝ᵥ probe) ^ 2
        + (D.atom third ⬝ᵥ probe) ^ 2 - probe ⬝ᵥ probe := by
  rw [gap_reading_diag, Finset.sum_insert (by simp [hfs, hft]),
    Finset.sum_insert (by simp [hst]), Finset.sum_singleton]
  ring

/-- **THE READING FLOOR OF A WEAK DOMINATOR.**  A dominating triple reads every
probe with total squared energy at least the squared norm of the probe. -/
theorem sq_reading_sum_ge_of_dominates (D : WeightedDesign m 3)
    {first second third : Fin m}
    (hfs : first ≠ second) (hft : first ≠ third) (hst : second ≠ third)
    (hdom : Dominates D {first, second, third}) (probe : Fin 3 → ℝ) :
    probe ⬝ᵥ probe ≤ (D.atom first ⬝ᵥ probe) ^ 2 + (D.atom second ⬝ᵥ probe) ^ 2
      + (D.atom third ⬝ᵥ probe) ^ 2 := by
  have hform := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hdom).2 probe
  rw [star_trivial, gap_form_triple D hfs hft hst] at hform
  linarith

/-- **THE HEIGHT LAW.**  If a probe is orthogonal to two atoms of a weak
dominator, the third atom reads it with squared reading at least the squared
norm.  With a unit probe this says that the third atom stands at height one
above the plane of the other two. -/
theorem sq_reading_ge_of_dominates_of_orthogonal (D : WeightedDesign m 3)
    {first second third : Fin m}
    (hfs : first ≠ second) (hft : first ≠ third) (hst : second ≠ third)
    (hdom : Dominates D {first, second, third}) {probe : Fin 3 → ℝ}
    (hfirst : D.atom first ⬝ᵥ probe = 0) (hsecond : D.atom second ⬝ᵥ probe = 0) :
    probe ⬝ᵥ probe ≤ (D.atom third ⬝ᵥ probe) ^ 2 := by
  have hsum := sq_reading_sum_ge_of_dominates D hfs hft hst hdom probe
  rw [hfirst, hsecond] at hsum
  simpa using hsum

/-! ## 2. The floor that two dominating completions give the complement -/

/-- **TWO DOMINATING COMPLETIONS LIFT THE COMPLEMENT TRIPLE.**  The pair
`{left, right}` carries a circuit atom in its own plane and two completions that
dominate.  Along the normal of the pair plane the complement triple then has gap
form at least the squared norm of that normal. -/
theorem complementTriple_normal_form_ge (D : WeightedDesign m 3)
    {left right inPlane firstOut secondOut : Fin m}
    (hlr : left ≠ right) (hlf : left ≠ firstOut) (hrf : right ≠ firstOut)
    (hls : left ≠ secondOut) (hrs : right ≠ secondOut)
    (hif : inPlane ≠ firstOut) (his : inPlane ≠ secondOut)
    (hfs : firstOut ≠ secondOut)
    (hplane : tripleBracket (D.atom left) (D.atom right) (D.atom inPlane) = 0)
    (hfirst : Dominates D {left, right, firstOut})
    (hsecond : Dominates D {left, right, secondOut}) :
    bracketNormal (D.atom left) (D.atom right)
        ⬝ᵥ bracketNormal (D.atom left) (D.atom right)
      ≤ bracketNormal (D.atom left) (D.atom right)
        ⬝ᵥ ((subsetSum D {inPlane, firstOut, secondOut} - 1)
          *ᵥ bracketNormal (D.atom left) (D.atom right)) := by
  set normal := bracketNormal (D.atom left) (D.atom right) with hnormal
  have hleftRead : D.atom left ⬝ᵥ normal = 0 := by
    rw [dotProduct_comm, hnormal]
    exact bracketNormal_dotProduct_left _ _
  have hrightRead : D.atom right ⬝ᵥ normal = 0 := by
    rw [dotProduct_comm, hnormal]
    exact bracketNormal_dotProduct_right _ _
  have hinRead : D.atom inPlane ⬝ᵥ normal = 0 := by
    rw [dotProduct_comm, hnormal, ← tripleBracket_eq_bracketNormal_dotProduct]
    exact hplane
  have hfirstFloor := sq_reading_ge_of_dominates_of_orthogonal D hlr hlf hrf
    hfirst hleftRead hrightRead
  have hsecondFloor := sq_reading_ge_of_dominates_of_orthogonal D hlr hls hrs
    hsecond hleftRead hrightRead
  rw [gap_form_triple D hif his hfs, hinRead]
  have hzero : (0 : ℝ) ^ 2 = 0 := by norm_num
  rw [hzero]
  linarith

/-- The same floor is strict at a primitive design, because the normal of two
atoms that are not parallel is not the zero vector. -/
theorem complementTriple_normal_form_pos (D : WeightedDesign m 3)
    (hsize : 2 ≤ m) (hprimitive : IsPrimitiveDesign D)
    {left right inPlane firstOut secondOut : Fin m}
    (hlr : left ≠ right) (hlf : left ≠ firstOut) (hrf : right ≠ firstOut)
    (hls : left ≠ secondOut) (hrs : right ≠ secondOut)
    (hif : inPlane ≠ firstOut) (his : inPlane ≠ secondOut)
    (hfs : firstOut ≠ secondOut)
    (hplane : tripleBracket (D.atom left) (D.atom right) (D.atom inPlane) = 0)
    (hfirst : Dominates D {left, right, firstOut})
    (hsecond : Dominates D {left, right, secondOut}) :
    0 < bracketNormal (D.atom left) (D.atom right)
      ⬝ᵥ ((subsetSum D {inPlane, firstOut, secondOut} - 1)
        *ᵥ bracketNormal (D.atom left) (D.atom right)) := by
  have hleftNe : D.atom left ≠ 0 :=
    atom_ne_zero_of_isPrimitiveDesign hsize D hprimitive left
  have hnormalNe : bracketNormal (D.atom left) (D.atom right) ≠ 0 :=
    bracketNormal_ne_zero_of_not_parallel _ _ hleftNe
      (fun ratio => hprimitive left right ratio hlr)
  have hnormPos : 0 < bracketNormal (D.atom left) (D.atom right)
      ⬝ᵥ bracketNormal (D.atom left) (D.atom right) := by
    rcases (dotProduct_self_nonneg
      (bracketNormal (D.atom left) (D.atom right))).lt_or_eq with hpos | hzero
    · exact hpos
    · exact absurd (eq_zero_of_dotProduct_self_eq_zero hzero.symm) hnormalNe
  have hfloor := complementTriple_normal_form_ge D hlr hlf hrf hls hrs hif his
    hfs hplane hfirst hsecond
  linarith

/-! ## 3. The three floors of the `K4` circuit incidence -/

/-- **THE COMPLEMENT OF A `K4` INCIDENCE IS POSITIVE ALONG THREE NORMALS.**
Every pair of the dominating triple carries its own circuit atom and two
dominating completions, so the complement triple has strictly positive gap form
along all three plane normals. -/
theorem kFourIncidence_complement_three_floors (D : WeightedDesign 6 3)
    (hprimitive : IsPrimitiveDesign D) {baseA baseB baseC circuitAB circuitAC
      circuitBC : Fin 6}
    (hAB : baseA ≠ baseB) (hAC : baseA ≠ baseC) (hBC : baseB ≠ baseC)
    (hAx : baseA ≠ circuitAB) (hBx : baseB ≠ circuitAB) (hCx : baseC ≠ circuitAB)
    (hAy : baseA ≠ circuitAC) (hBy : baseB ≠ circuitAC) (hCy : baseC ≠ circuitAC)
    (hAz : baseA ≠ circuitBC) (hBz : baseB ≠ circuitBC) (hCz : baseC ≠ circuitBC)
    (hxy : circuitAB ≠ circuitAC) (hxz : circuitAB ≠ circuitBC)
    (hyz : circuitAC ≠ circuitBC)
    (hplaneAB : tripleBracket (D.atom baseA) (D.atom baseB) (D.atom circuitAB) = 0)
    (hplaneAC : tripleBracket (D.atom baseA) (D.atom baseC) (D.atom circuitAC) = 0)
    (hplaneBC : tripleBracket (D.atom baseB) (D.atom baseC) (D.atom circuitBC) = 0)
    (hfanABy : Dominates D {baseA, baseB, circuitAC})
    (hfanABz : Dominates D {baseA, baseB, circuitBC})
    (hfanACx : Dominates D {baseA, baseC, circuitAB})
    (hfanACz : Dominates D {baseA, baseC, circuitBC})
    (hfanBCx : Dominates D {baseB, baseC, circuitAB})
    (hfanBCy : Dominates D {baseB, baseC, circuitAC}) :
    (0 < bracketNormal (D.atom baseA) (D.atom baseB)
        ⬝ᵥ ((subsetSum D {circuitAB, circuitAC, circuitBC} - 1)
          *ᵥ bracketNormal (D.atom baseA) (D.atom baseB)))
      ∧ (0 < bracketNormal (D.atom baseA) (D.atom baseC)
        ⬝ᵥ ((subsetSum D {circuitAB, circuitAC, circuitBC} - 1)
          *ᵥ bracketNormal (D.atom baseA) (D.atom baseC)))
      ∧ (0 < bracketNormal (D.atom baseB) (D.atom baseC)
        ⬝ᵥ ((subsetSum D {circuitAB, circuitAC, circuitBC} - 1)
          *ᵥ bracketNormal (D.atom baseB) (D.atom baseC))) := by
  have hsize : (2 : ℕ) ≤ 6 := by norm_num
  refine ⟨?_, ?_, ?_⟩
  · exact complementTriple_normal_form_pos D hsize hprimitive hAB hAy hBy hAz hBz
      hxy hxz hyz hplaneAB hfanABy hfanABz
  · have hset : ({circuitAC, circuitAB, circuitBC} : Finset (Fin 6))
        = {circuitAB, circuitAC, circuitBC} := by
      ext label
      simp only [Finset.mem_insert, Finset.mem_singleton]
      tauto
    have hfloor := complementTriple_normal_form_pos D hsize hprimitive hAC hAx
      hCx hAz hCz (Ne.symm hxy) hyz hxz hplaneAC hfanACx hfanACz
    rwa [hset] at hfloor
  · have hset : ({circuitBC, circuitAB, circuitAC} : Finset (Fin 6))
        = {circuitAB, circuitAC, circuitBC} := by
      ext label
      simp only [Finset.mem_insert, Finset.mem_singleton]
      tauto
    have hfloor := complementTriple_normal_form_pos D hsize hprimitive hBC hBx
      hCx hBy hCy (Ne.symm hxz) (Ne.symm hyz) hxy hplaneBC hfanBCx hfanBCy
    rwa [hset] at hfloor

end Gtz
