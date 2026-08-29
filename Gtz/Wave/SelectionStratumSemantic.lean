/-
# Semantic determinant bridge for the closed selection stratum

This module gives the scalar chart its actual five-atom Gram semantics.  The
three planar class representatives have Gram

```
  [1+a^2,   ab,     ag]
  [ab,      1+b^2, -bg]
  [ag,     -bg,     1+g^2],
```

and the five readings are

```
  ka,
  -kb+(1-r1)dl,  -kb-r1 dl,
  -kg+(1-r3)et,  -kg-r3 et.
```

Using `tripleDetForm`, the weak triple `{0,1,2}` is exactly `stratumWDet`,
the mirror triple `{0,3,4}` is exactly `stratumMirrorDet`, and the four
one-of-each triples are exactly `stratumLineDet` at the corresponding
deviations.  The final theorem feeds these determinant signs directly to
`stratum_selection_closed`.
-/
import Gtz.Wave.SelectionShiftedFinish
import Gtz.Wave.TripleDeterminantCells

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Gtz

/-- Fixed class pattern `(alpha)(beta beta)(gamma gamma)`. -/
def selectionStratumClass : Fin 5 → Fin 3 := ![0, 1, 1, 2, 2]

/-- Gram matrix of the three planar class representatives. -/
def selectionStratumPlaneGram (a b g : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of ![![1+a^2, a*b, a*g], ![a*b, 1+b^2, -(b*g)],
    ![a*g, -(b*g), 1+g^2]]

/-- The five axis readings of the stratum chart. -/
def selectionStratumReading (a b g k dl et r1 r3 : ℝ) : Fin 5 → ℝ :=
  ![k*a, -(k*b)+(1-r1)*dl, -(k*b)-r1*dl,
    -(k*g)+(1-r3)*et, -(k*g)-r3*et]

/-- Full leverage excess of one chart atom. -/
def selectionStratumFullExcess
    (a b g k dl et r1 r3 : ℝ) (i : Fin 5) : ℝ :=
  selectionStratumPlaneGram a b g (selectionStratumClass i) (selectionStratumClass i)
    - 1 + selectionStratumReading a b g k dl et r1 r3 i ^ 2

/-- Full pairing of two chart atoms. -/
def selectionStratumFullPairing
    (a b g k dl et r1 r3 : ℝ) (i j : Fin 5) : ℝ :=
  selectionStratumPlaneGram a b g (selectionStratumClass i) (selectionStratumClass j)
    + selectionStratumReading a b g k dl et r1 r3 i
      * selectionStratumReading a b g k dl et r1 r3 j

/-- Triple gap determinant read purely from the chart Gram data. -/
def selectionStratumTripleDet
    (a b g k dl et r1 r3 : ℝ) (i j l : Fin 5) : ℝ :=
  tripleDetForm
    (selectionStratumFullExcess a b g k dl et r1 r3 i)
    (selectionStratumFullExcess a b g k dl et r1 r3 j)
    (selectionStratumFullExcess a b g k dl et r1 r3 l)
    (selectionStratumFullPairing a b g k dl et r1 r3 i j)
    (selectionStratumFullPairing a b g k dl et r1 r3 i l)
    (selectionStratumFullPairing a b g k dl et r1 r3 j l)

/-- The chosen weak triple is exactly the W polynomial. -/
theorem selectionStratumTripleDet_zero_one_two
    (a b g k dl et r1 r3 : ℝ) :
    selectionStratumTripleDet a b g k dl et r1 r3 0 1 2
      = stratumWDet a b k dl r1 := by
  simp [selectionStratumTripleDet, selectionStratumFullExcess,
    selectionStratumFullPairing, selectionStratumReading,
    selectionStratumPlaneGram, selectionStratumClass, tripleDetForm,
    stratumWDet, Matrix.of_apply]
  ring

/-- The alpha-gamma-gamma triple is exactly the mirror polynomial. -/
theorem selectionStratumTripleDet_zero_three_four
    (a b g k dl et r1 r3 : ℝ) :
    selectionStratumTripleDet a b g k dl et r1 r3 0 3 4
      = stratumMirrorDet a g k et r3 := by
  simp [selectionStratumTripleDet, selectionStratumFullExcess,
    selectionStratumFullPairing, selectionStratumReading,
    selectionStratumPlaneGram, selectionStratumClass, tripleDetForm,
    stratumMirrorDet, Matrix.of_apply]
  ring

/-- First corner of the one-of-each rectangle. -/
theorem selectionStratumTripleDet_zero_one_three
    (a b g k dl et r1 r3 : ℝ)
    (hexcess : a^2 + b^2 + g^2 + 1 = 4*a^2*b^2*g^2) :
    selectionStratumTripleDet a b g k dl et r1 r3 0 1 3
      = stratumLineDet a b g k ((1-r1)*dl) ((1-r3)*et) := by
  simp [selectionStratumTripleDet, selectionStratumFullExcess,
    selectionStratumFullPairing, selectionStratumReading,
    selectionStratumPlaneGram, selectionStratumClass, tripleDetForm,
    stratumLineDet, Matrix.of_apply]
  nlinarith [hexcess]

/-- Second corner of the one-of-each rectangle. -/
theorem selectionStratumTripleDet_zero_one_four
    (a b g k dl et r1 r3 : ℝ)
    (hexcess : a^2 + b^2 + g^2 + 1 = 4*a^2*b^2*g^2) :
    selectionStratumTripleDet a b g k dl et r1 r3 0 1 4
      = stratumLineDet a b g k ((1-r1)*dl) (-r3*et) := by
  simp [selectionStratumTripleDet, selectionStratumFullExcess,
    selectionStratumFullPairing, selectionStratumReading,
    selectionStratumPlaneGram, selectionStratumClass, tripleDetForm,
    stratumLineDet, Matrix.of_apply]
  nlinarith [hexcess]

/-- Third corner of the one-of-each rectangle. -/
theorem selectionStratumTripleDet_zero_two_three
    (a b g k dl et r1 r3 : ℝ)
    (hexcess : a^2 + b^2 + g^2 + 1 = 4*a^2*b^2*g^2) :
    selectionStratumTripleDet a b g k dl et r1 r3 0 2 3
      = stratumLineDet a b g k (-r1*dl) ((1-r3)*et) := by
  simp [selectionStratumTripleDet, selectionStratumFullExcess,
    selectionStratumFullPairing, selectionStratumReading,
    selectionStratumPlaneGram, selectionStratumClass, tripleDetForm,
    stratumLineDet, Matrix.of_apply]
  nlinarith [hexcess]

/-- Fourth corner of the one-of-each rectangle. -/
theorem selectionStratumTripleDet_zero_two_four
    (a b g k dl et r1 r3 : ℝ)
    (hexcess : a^2 + b^2 + g^2 + 1 = 4*a^2*b^2*g^2) :
    selectionStratumTripleDet a b g k dl et r1 r3 0 2 4
      = stratumLineDet a b g k (-r1*dl) (-r3*et) := by
  simp [selectionStratumTripleDet, selectionStratumFullExcess,
    selectionStratumFullPairing, selectionStratumReading,
    selectionStratumPlaneGram, selectionStratumClass, tripleDetForm,
    stratumLineDet, Matrix.of_apply]
  nlinarith [hexcess]

/-- **THE FIVE ACTUAL CHART DETERMINANTS CLOSE THE CERTIFICATE.** -/
theorem selectionStratum_certificate_le_one
    {a b g k dl et r1 r3 : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hg : 0 < g) (hk : 0 < k)
    (hr1zero : 0 ≤ r1) (hr1one : r1 ≤ 1)
    (hr3zero : 0 ≤ r3) (hr3one : r3 ≤ 1)
    (hexcess : a^2 + b^2 + g^2 + 1 = 4*a^2*b^2*g^2)
    (hweak : selectionStratumTripleDet a b g k dl et r1 r3 0 1 2 = 0)
    (hmirror : selectionStratumTripleDet a b g k dl et r1 r3 0 3 4 ≤ 0)
    (h11 : selectionStratumTripleDet a b g k dl et r1 r3 0 1 3 ≤ 0)
    (h12 : selectionStratumTripleDet a b g k dl et r1 r3 0 1 4 ≤ 0)
    (h21 : selectionStratumTripleDet a b g k dl et r1 r3 0 2 3 ≤ 0)
    (h22 : selectionStratumTripleDet a b g k dl et r1 r3 0 2 4 ≤ 0) :
    3*k^2 + 2*((r1*(1-r1)*dl^2)/(2*b^2+1))
        + 2*((r3*(1-r3)*et^2)/(2*g^2+1)) ≤ 1 := by
  rw [selectionStratumTripleDet_zero_one_two] at hweak
  rw [selectionStratumTripleDet_zero_three_four] at hmirror
  rw [selectionStratumTripleDet_zero_one_three _ _ _ _ _ _ _ _ hexcess] at h11
  rw [selectionStratumTripleDet_zero_one_four _ _ _ _ _ _ _ _ hexcess] at h12
  rw [selectionStratumTripleDet_zero_two_three _ _ _ _ _ _ _ _ hexcess] at h21
  rw [selectionStratumTripleDet_zero_two_four _ _ _ _ _ _ _ _ hexcess] at h22
  exact stratum_selection_closed ha hb hg hk hr1zero hr1one hr3zero hr3one
    hexcess hweak hmirror h11 h12 h21 h22

end Gtz
