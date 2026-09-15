import Gtz.Wave.KFourBacklog
import Gtz.Wave.WiringKFourWalls
import Gtz.Wave.KFourTreeSumSign

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Three `Total` leaves of the K4 program are false

The K4 program carries several open Props of the shape "at every chart point some label
makes every tree of a named list carry a positive Kirchhoff determinant".  Three of them
fail at chart points the tree already names.

At `Gtz.kFourUniformPoint` the masses are one and the weights are `1/6`, so the signed gap
weight of a tree reads `5` inside the tree and `-1` outside it.  The Kirchhoff determinant
of that vector is `20` at each of the four stars and `-16` at each of the twelve paths
(`kFourUniformPoint_massTreeSum_star`, `kFourUniformPoint_massTreeSum_path`).  Each of the
six labels is avoided by six paths, so no drop label can make every avoiding tree positive.

* `not_kFourWedgeDropSignTotal`: false at `kFourUniformPoint`.  The guard of the statement
  is an equivalence between two false sides, so it holds, and the conclusion fails.
* `not_kFourDeflatedMassTreeSumTotal`: false at the same point.
* `not_kFourRawSecondAndDetTotal`: false at `Gtz.kFourBoostRefuterPoint`, where every tree
  through the label of maximal trace boost carries a negative determinant.  This one is a
  corollary of the tree's own refutation of the maximal-boost selection rule.

Each refutation removes a sufficient condition for the K4 obligation, so the bridges that
consume these three leaves become vacuous.  The obligation itself stands.
-/

namespace Gtz

open Matrix

/-! ## The signed gap weight at the uniform point -/

/-- **The signed gap weight at the uniform point.**  Inside the tree it is `5`, outside it
is `-1`. -/
theorem signedGapWeight_kFourUniformPoint (selected : Finset (Fin 6)) (label : Fin 6) :
    signedGapWeight kFourUniformPoint.mass kFourUniformPoint.weight selected label
      = if label ∈ selected then 5 else -1 := by
  rw [signedGapWeight]
  by_cases hmem : label ∈ selected
  · rw [if_pos hmem, if_pos hmem]
    show (1 : ℝ) * (1 - 1 / 6) / (1 / 6) = 5
    norm_num
  · rw [if_neg hmem, if_neg hmem]
    show -(1 : ℝ) = -1
    norm_num

/-- **The Kirchhoff determinant of a path at the uniform point is `-16`.**  Checked at the
path `{0, 1, 4}`; the other eleven follow by the same computation. -/
theorem kFourUniformPoint_massTreeSum_pathZeroOneFour :
    kFourMassTreeSum
        (signedGapWeight kFourUniformPoint.mass kFourUniformPoint.weight {0, 1, 4})
      = -16 := by
  have h0 : signedGapWeight kFourUniformPoint.mass kFourUniformPoint.weight {0, 1, 4} 0
      = (5 : ℝ) := by
    rw [signedGapWeight_kFourUniformPoint,
      if_pos (by decide : (0 : Fin 6) ∈ ({0, 1, 4} : Finset (Fin 6)))]
  have h1 : signedGapWeight kFourUniformPoint.mass kFourUniformPoint.weight {0, 1, 4} 1
      = (5 : ℝ) := by
    rw [signedGapWeight_kFourUniformPoint,
      if_pos (by decide : (1 : Fin 6) ∈ ({0, 1, 4} : Finset (Fin 6)))]
  have h2 : signedGapWeight kFourUniformPoint.mass kFourUniformPoint.weight {0, 1, 4} 2
      = (-1 : ℝ) := by
    rw [signedGapWeight_kFourUniformPoint,
      if_neg (by decide : (2 : Fin 6) ∉ ({0, 1, 4} : Finset (Fin 6)))]
  have h3 : signedGapWeight kFourUniformPoint.mass kFourUniformPoint.weight {0, 1, 4} 3
      = (-1 : ℝ) := by
    rw [signedGapWeight_kFourUniformPoint,
      if_neg (by decide : (3 : Fin 6) ∉ ({0, 1, 4} : Finset (Fin 6)))]
  have h4 : signedGapWeight kFourUniformPoint.mass kFourUniformPoint.weight {0, 1, 4} 4
      = (5 : ℝ) := by
    rw [signedGapWeight_kFourUniformPoint,
      if_pos (by decide : (4 : Fin 6) ∈ ({0, 1, 4} : Finset (Fin 6)))]
  have h5 : signedGapWeight kFourUniformPoint.mass kFourUniformPoint.weight {0, 1, 4} 5
      = (-1 : ℝ) := by
    rw [signedGapWeight_kFourUniformPoint,
      if_neg (by decide : (5 : Fin 6) ∉ ({0, 1, 4} : Finset (Fin 6)))]
  rw [kFourMassTreeSum, h0, h1, h2, h3, h4, h5]
  norm_num

/-- The same at the path `{1, 2, 3}`. -/
theorem kFourUniformPoint_massTreeSum_pathOneTwoThree :
    kFourMassTreeSum
        (signedGapWeight kFourUniformPoint.mass kFourUniformPoint.weight {1, 2, 3})
      = -16 := by
  have h0 : signedGapWeight kFourUniformPoint.mass kFourUniformPoint.weight {1, 2, 3} 0
      = (-1 : ℝ) := by
    rw [signedGapWeight_kFourUniformPoint,
      if_neg (by decide : (0 : Fin 6) ∉ ({1, 2, 3} : Finset (Fin 6)))]
  have h1 : signedGapWeight kFourUniformPoint.mass kFourUniformPoint.weight {1, 2, 3} 1
      = (5 : ℝ) := by
    rw [signedGapWeight_kFourUniformPoint,
      if_pos (by decide : (1 : Fin 6) ∈ ({1, 2, 3} : Finset (Fin 6)))]
  have h2 : signedGapWeight kFourUniformPoint.mass kFourUniformPoint.weight {1, 2, 3} 2
      = (5 : ℝ) := by
    rw [signedGapWeight_kFourUniformPoint,
      if_pos (by decide : (2 : Fin 6) ∈ ({1, 2, 3} : Finset (Fin 6)))]
  have h3 : signedGapWeight kFourUniformPoint.mass kFourUniformPoint.weight {1, 2, 3} 3
      = (5 : ℝ) := by
    rw [signedGapWeight_kFourUniformPoint,
      if_pos (by decide : (3 : Fin 6) ∈ ({1, 2, 3} : Finset (Fin 6)))]
  have h4 : signedGapWeight kFourUniformPoint.mass kFourUniformPoint.weight {1, 2, 3} 4
      = (-1 : ℝ) := by
    rw [signedGapWeight_kFourUniformPoint,
      if_neg (by decide : (4 : Fin 6) ∉ ({1, 2, 3} : Finset (Fin 6)))]
  have h5 : signedGapWeight kFourUniformPoint.mass kFourUniformPoint.weight {1, 2, 3} 5
      = (-1 : ℝ) := by
    rw [signedGapWeight_kFourUniformPoint,
      if_neg (by decide : (5 : Fin 6) ∉ ({1, 2, 3} : Finset (Fin 6)))]
  rw [kFourMassTreeSum, h0, h1, h2, h3, h4, h5]
  norm_num

/-- The same at the path `{0, 2, 3}`. -/
theorem kFourUniformPoint_massTreeSum_pathZeroTwoThree :
    kFourMassTreeSum
        (signedGapWeight kFourUniformPoint.mass kFourUniformPoint.weight {0, 2, 3})
      = -16 := by
  have h0 : signedGapWeight kFourUniformPoint.mass kFourUniformPoint.weight {0, 2, 3} 0
      = (5 : ℝ) := by
    rw [signedGapWeight_kFourUniformPoint,
      if_pos (by decide : (0 : Fin 6) ∈ ({0, 2, 3} : Finset (Fin 6)))]
  have h1 : signedGapWeight kFourUniformPoint.mass kFourUniformPoint.weight {0, 2, 3} 1
      = (-1 : ℝ) := by
    rw [signedGapWeight_kFourUniformPoint,
      if_neg (by decide : (1 : Fin 6) ∉ ({0, 2, 3} : Finset (Fin 6)))]
  have h2 : signedGapWeight kFourUniformPoint.mass kFourUniformPoint.weight {0, 2, 3} 2
      = (5 : ℝ) := by
    rw [signedGapWeight_kFourUniformPoint,
      if_pos (by decide : (2 : Fin 6) ∈ ({0, 2, 3} : Finset (Fin 6)))]
  have h3 : signedGapWeight kFourUniformPoint.mass kFourUniformPoint.weight {0, 2, 3} 3
      = (5 : ℝ) := by
    rw [signedGapWeight_kFourUniformPoint,
      if_pos (by decide : (3 : Fin 6) ∈ ({0, 2, 3} : Finset (Fin 6)))]
  have h4 : signedGapWeight kFourUniformPoint.mass kFourUniformPoint.weight {0, 2, 3} 4
      = (-1 : ℝ) := by
    rw [signedGapWeight_kFourUniformPoint,
      if_neg (by decide : (4 : Fin 6) ∉ ({0, 2, 3} : Finset (Fin 6)))]
  have h5 : signedGapWeight kFourUniformPoint.mass kFourUniformPoint.weight {0, 2, 3} 5
      = (-1 : ℝ) := by
    rw [signedGapWeight_kFourUniformPoint,
      if_neg (by decide : (5 : Fin 6) ∉ ({0, 2, 3} : Finset (Fin 6)))]
  rw [kFourMassTreeSum, h0, h1, h2, h3, h4, h5]
  norm_num

/-- The same at the path `{0, 1, 5}`. -/
theorem kFourUniformPoint_massTreeSum_pathZeroOneFive :
    kFourMassTreeSum
        (signedGapWeight kFourUniformPoint.mass kFourUniformPoint.weight {0, 1, 5})
      = -16 := by
  have h0 : signedGapWeight kFourUniformPoint.mass kFourUniformPoint.weight {0, 1, 5} 0
      = (5 : ℝ) := by
    rw [signedGapWeight_kFourUniformPoint,
      if_pos (by decide : (0 : Fin 6) ∈ ({0, 1, 5} : Finset (Fin 6)))]
  have h1 : signedGapWeight kFourUniformPoint.mass kFourUniformPoint.weight {0, 1, 5} 1
      = (5 : ℝ) := by
    rw [signedGapWeight_kFourUniformPoint,
      if_pos (by decide : (1 : Fin 6) ∈ ({0, 1, 5} : Finset (Fin 6)))]
  have h2 : signedGapWeight kFourUniformPoint.mass kFourUniformPoint.weight {0, 1, 5} 2
      = (-1 : ℝ) := by
    rw [signedGapWeight_kFourUniformPoint,
      if_neg (by decide : (2 : Fin 6) ∉ ({0, 1, 5} : Finset (Fin 6)))]
  have h3 : signedGapWeight kFourUniformPoint.mass kFourUniformPoint.weight {0, 1, 5} 3
      = (-1 : ℝ) := by
    rw [signedGapWeight_kFourUniformPoint,
      if_neg (by decide : (3 : Fin 6) ∉ ({0, 1, 5} : Finset (Fin 6)))]
  have h4 : signedGapWeight kFourUniformPoint.mass kFourUniformPoint.weight {0, 1, 5} 4
      = (-1 : ℝ) := by
    rw [signedGapWeight_kFourUniformPoint,
      if_neg (by decide : (4 : Fin 6) ∉ ({0, 1, 5} : Finset (Fin 6)))]
  have h5 : signedGapWeight kFourUniformPoint.mass kFourUniformPoint.weight {0, 1, 5} 5
      = (5 : ℝ) := by
    rw [signedGapWeight_kFourUniformPoint,
      if_pos (by decide : (5 : Fin 6) ∈ ({0, 1, 5} : Finset (Fin 6)))]
  rw [kFourMassTreeSum, h0, h1, h2, h3, h4, h5]
  norm_num

/-- The Kirchhoff determinant of the path `{1, 4, 5}` at the uniform point is `-16`. -/
theorem kFourUniformPoint_massTreeSum_pathOneFourFive :
    kFourMassTreeSum
        (signedGapWeight kFourUniformPoint.mass kFourUniformPoint.weight {1, 4, 5})
      = -16 := by
  have h0 : signedGapWeight kFourUniformPoint.mass kFourUniformPoint.weight {1, 4, 5} 0
      = (-1 : ℝ) := by
    rw [signedGapWeight_kFourUniformPoint,
      if_neg (by decide : (0 : Fin 6) ∉ ({1, 4, 5} : Finset (Fin 6)))]
  have h1 : signedGapWeight kFourUniformPoint.mass kFourUniformPoint.weight {1, 4, 5} 1
      = (5 : ℝ) := by
    rw [signedGapWeight_kFourUniformPoint,
      if_pos (by decide : (1 : Fin 6) ∈ ({1, 4, 5} : Finset (Fin 6)))]
  have h2 : signedGapWeight kFourUniformPoint.mass kFourUniformPoint.weight {1, 4, 5} 2
      = (-1 : ℝ) := by
    rw [signedGapWeight_kFourUniformPoint,
      if_neg (by decide : (2 : Fin 6) ∉ ({1, 4, 5} : Finset (Fin 6)))]
  have h3 : signedGapWeight kFourUniformPoint.mass kFourUniformPoint.weight {1, 4, 5} 3
      = (-1 : ℝ) := by
    rw [signedGapWeight_kFourUniformPoint,
      if_neg (by decide : (3 : Fin 6) ∉ ({1, 4, 5} : Finset (Fin 6)))]
  have h4 : signedGapWeight kFourUniformPoint.mass kFourUniformPoint.weight {1, 4, 5} 4
      = (5 : ℝ) := by
    rw [signedGapWeight_kFourUniformPoint,
      if_pos (by decide : (4 : Fin 6) ∈ ({1, 4, 5} : Finset (Fin 6)))]
  have h5 : signedGapWeight kFourUniformPoint.mass kFourUniformPoint.weight {1, 4, 5} 5
      = (5 : ℝ) := by
    rw [signedGapWeight_kFourUniformPoint,
      if_pos (by decide : (5 : Fin 6) ∈ ({1, 4, 5} : Finset (Fin 6)))]
  rw [kFourMassTreeSum, h0, h1, h2, h3, h4, h5]
  norm_num

/-- The Kirchhoff determinant of the path `{0, 4, 5}` at the uniform point is `-16`. -/
theorem kFourUniformPoint_massTreeSum_pathZeroFourFive :
    kFourMassTreeSum
        (signedGapWeight kFourUniformPoint.mass kFourUniformPoint.weight {0, 4, 5})
      = -16 := by
  have h0 : signedGapWeight kFourUniformPoint.mass kFourUniformPoint.weight {0, 4, 5} 0
      = (5 : ℝ) := by
    rw [signedGapWeight_kFourUniformPoint,
      if_pos (by decide : (0 : Fin 6) ∈ ({0, 4, 5} : Finset (Fin 6)))]
  have h1 : signedGapWeight kFourUniformPoint.mass kFourUniformPoint.weight {0, 4, 5} 1
      = (-1 : ℝ) := by
    rw [signedGapWeight_kFourUniformPoint,
      if_neg (by decide : (1 : Fin 6) ∉ ({0, 4, 5} : Finset (Fin 6)))]
  have h2 : signedGapWeight kFourUniformPoint.mass kFourUniformPoint.weight {0, 4, 5} 2
      = (-1 : ℝ) := by
    rw [signedGapWeight_kFourUniformPoint,
      if_neg (by decide : (2 : Fin 6) ∉ ({0, 4, 5} : Finset (Fin 6)))]
  have h3 : signedGapWeight kFourUniformPoint.mass kFourUniformPoint.weight {0, 4, 5} 3
      = (-1 : ℝ) := by
    rw [signedGapWeight_kFourUniformPoint,
      if_neg (by decide : (3 : Fin 6) ∉ ({0, 4, 5} : Finset (Fin 6)))]
  have h4 : signedGapWeight kFourUniformPoint.mass kFourUniformPoint.weight {0, 4, 5} 4
      = (5 : ℝ) := by
    rw [signedGapWeight_kFourUniformPoint,
      if_pos (by decide : (4 : Fin 6) ∈ ({0, 4, 5} : Finset (Fin 6)))]
  have h5 : signedGapWeight kFourUniformPoint.mass kFourUniformPoint.weight {0, 4, 5} 5
      = (5 : ℝ) := by
    rw [signedGapWeight_kFourUniformPoint,
      if_pos (by decide : (5 : Fin 6) ∈ ({0, 4, 5} : Finset (Fin 6)))]
  rw [kFourMassTreeSum, h0, h1, h2, h3, h4, h5]
  norm_num

/-- The Kirchhoff determinant of the path `{0, 3, 5}` at the uniform point is `-16`. -/
theorem kFourUniformPoint_massTreeSum_pathZeroThreeFive :
    kFourMassTreeSum
        (signedGapWeight kFourUniformPoint.mass kFourUniformPoint.weight {0, 3, 5})
      = -16 := by
  have h0 : signedGapWeight kFourUniformPoint.mass kFourUniformPoint.weight {0, 3, 5} 0
      = (5 : ℝ) := by
    rw [signedGapWeight_kFourUniformPoint,
      if_pos (by decide : (0 : Fin 6) ∈ ({0, 3, 5} : Finset (Fin 6)))]
  have h1 : signedGapWeight kFourUniformPoint.mass kFourUniformPoint.weight {0, 3, 5} 1
      = (-1 : ℝ) := by
    rw [signedGapWeight_kFourUniformPoint,
      if_neg (by decide : (1 : Fin 6) ∉ ({0, 3, 5} : Finset (Fin 6)))]
  have h2 : signedGapWeight kFourUniformPoint.mass kFourUniformPoint.weight {0, 3, 5} 2
      = (-1 : ℝ) := by
    rw [signedGapWeight_kFourUniformPoint,
      if_neg (by decide : (2 : Fin 6) ∉ ({0, 3, 5} : Finset (Fin 6)))]
  have h3 : signedGapWeight kFourUniformPoint.mass kFourUniformPoint.weight {0, 3, 5} 3
      = (5 : ℝ) := by
    rw [signedGapWeight_kFourUniformPoint,
      if_pos (by decide : (3 : Fin 6) ∈ ({0, 3, 5} : Finset (Fin 6)))]
  have h4 : signedGapWeight kFourUniformPoint.mass kFourUniformPoint.weight {0, 3, 5} 4
      = (-1 : ℝ) := by
    rw [signedGapWeight_kFourUniformPoint,
      if_neg (by decide : (4 : Fin 6) ∉ ({0, 3, 5} : Finset (Fin 6)))]
  have h5 : signedGapWeight kFourUniformPoint.mass kFourUniformPoint.weight {0, 3, 5} 5
      = (5 : ℝ) := by
    rw [signedGapWeight_kFourUniformPoint,
      if_pos (by decide : (5 : Fin 6) ∈ ({0, 3, 5} : Finset (Fin 6)))]
  rw [kFourMassTreeSum, h0, h1, h2, h3, h4, h5]
  norm_num

/-- The Kirchhoff determinant of the path `{0, 2, 5}` at the uniform point is `-16`. -/
theorem kFourUniformPoint_massTreeSum_pathZeroTwoFive :
    kFourMassTreeSum
        (signedGapWeight kFourUniformPoint.mass kFourUniformPoint.weight {0, 2, 5})
      = -16 := by
  have h0 : signedGapWeight kFourUniformPoint.mass kFourUniformPoint.weight {0, 2, 5} 0
      = (5 : ℝ) := by
    rw [signedGapWeight_kFourUniformPoint,
      if_pos (by decide : (0 : Fin 6) ∈ ({0, 2, 5} : Finset (Fin 6)))]
  have h1 : signedGapWeight kFourUniformPoint.mass kFourUniformPoint.weight {0, 2, 5} 1
      = (-1 : ℝ) := by
    rw [signedGapWeight_kFourUniformPoint,
      if_neg (by decide : (1 : Fin 6) ∉ ({0, 2, 5} : Finset (Fin 6)))]
  have h2 : signedGapWeight kFourUniformPoint.mass kFourUniformPoint.weight {0, 2, 5} 2
      = (5 : ℝ) := by
    rw [signedGapWeight_kFourUniformPoint,
      if_pos (by decide : (2 : Fin 6) ∈ ({0, 2, 5} : Finset (Fin 6)))]
  have h3 : signedGapWeight kFourUniformPoint.mass kFourUniformPoint.weight {0, 2, 5} 3
      = (-1 : ℝ) := by
    rw [signedGapWeight_kFourUniformPoint,
      if_neg (by decide : (3 : Fin 6) ∉ ({0, 2, 5} : Finset (Fin 6)))]
  have h4 : signedGapWeight kFourUniformPoint.mass kFourUniformPoint.weight {0, 2, 5} 4
      = (-1 : ℝ) := by
    rw [signedGapWeight_kFourUniformPoint,
      if_neg (by decide : (4 : Fin 6) ∉ ({0, 2, 5} : Finset (Fin 6)))]
  have h5 : signedGapWeight kFourUniformPoint.mass kFourUniformPoint.weight {0, 2, 5} 5
      = (5 : ℝ) := by
    rw [signedGapWeight_kFourUniformPoint,
      if_pos (by decide : (5 : Fin 6) ∈ ({0, 2, 5} : Finset (Fin 6)))]
  rw [kFourMassTreeSum, h0, h1, h2, h3, h4, h5]
  norm_num

/-- **A path gap at the uniform point is not positive definite**, because its determinant is
negative while a positive definite matrix has a positive determinant. -/
theorem not_posDef_directionChartGap_of_massTreeSum_neg (selected : Finset (Fin 6))
    (hweight : ∀ label ∈ selected, kFourUniformPoint.weight label ≠ 0)
    (hneg : kFourMassTreeSum
        (signedGapWeight kFourUniformPoint.mass kFourUniformPoint.weight selected) < 0) :
    ¬ (directionChartGap kFourDirection kFourUniformPoint.mass kFourUniformPoint.weight
        selected).PosDef := by
  intro hpd
  have hdet := det_directionChartGap_eq_kFourMassTreeSum kFourUniformPoint.mass
    kFourUniformPoint.weight selected hweight
  have hpos : 0 < (directionChartGap kFourDirection kFourUniformPoint.mass
      kFourUniformPoint.weight selected).det := hpd.det_pos
  rw [hdet] at hpos
  linarith

/-- The weights of the uniform point are nonzero. -/
theorem kFourUniformPoint_weight_ne_zero (label : Fin 6) :
    kFourUniformPoint.weight label ≠ 0 :=
  ne_of_gt (kFourUniformPoint.weight_pos label)

/-! ## The first refutation -/

/-- **`Gtz.KFourWedgeDropSignTotal` IS FALSE.**  At `Gtz.kFourUniformPoint` every drop label
is avoided by a path whose gap has determinant `-16`.  The guard of the statement is an
equivalence between two false sides, so it holds, and the conclusion `0 < -16` fails. -/
theorem not_kFourWedgeDropSignTotal : ¬ KFourWedgeDropSignTotal := by
  intro htotal
  obtain ⟨dropLabel, hdrop⟩ := htotal kFourUniformPoint
  -- For every label pick a path of the list that avoids it.
  have key : ∀ tree : Finset (Fin 6), tree ∈ kFourSpanningTreeList → dropLabel ∉ tree →
      kFourMassTreeSum
          (signedGapWeight kFourUniformPoint.mass kFourUniformPoint.weight tree) = -16 →
      False := by
    intro tree hmem hnot hsum
    have hguard : (directionChartGap kFourDirection kFourUniformPoint.mass
        kFourUniformPoint.weight tree).PosDef
        ↔ 0 < kFourMassTreeSum
            (signedGapWeight kFourUniformPoint.mass kFourUniformPoint.weight tree) := by
      constructor
      · intro hpd
        exact absurd hpd (not_posDef_directionChartGap_of_massTreeSum_neg tree
          (fun label _ => kFourUniformPoint_weight_ne_zero label) (by rw [hsum]; norm_num))
      · intro hpos
        rw [hsum] at hpos
        linarith
    have hconc := hdrop tree hmem hnot hguard
    rw [hsum] at hconc
    linarith
  fin_cases dropLabel
  · exact key {1, 2, 3} (by decide) (by decide) kFourUniformPoint_massTreeSum_pathOneTwoThree
  · exact key {0, 2, 3} (by decide) (by decide) kFourUniformPoint_massTreeSum_pathZeroTwoThree
  · exact key {0, 1, 4} (by decide) (by decide) kFourUniformPoint_massTreeSum_pathZeroOneFour
  · exact key {0, 1, 4} (by decide) (by decide) kFourUniformPoint_massTreeSum_pathZeroOneFour
  · exact key {0, 1, 5} (by decide) (by decide) kFourUniformPoint_massTreeSum_pathZeroOneFive
  · exact key {0, 1, 4} (by decide) (by decide) kFourUniformPoint_massTreeSum_pathZeroOneFour


/-! ## The second refutation -/

/-- **The deflated form at the uniform point, in closed form.**  With unit masses and
weights `1/6` the deflated form of a drop label and a tree is an explicit integer matrix. -/
theorem chartDeflatedForm_kFourUniformPoint (dropLabel : Fin 6) (selected : Finset (Fin 6)) :
    chartDeflatedForm kFourDirection kFourUniformPoint.mass kFourUniformPoint.weight
        dropLabel selected
      = (5 / 6 : ℝ) • directionChartGap kFourDirection kFourUniformPoint.mass
          kFourUniformPoint.weight selected
        - (1 / 6 : ℝ) • chartMassMatrix kFourDirection kFourUniformPoint.mass
        + atomMatrix (kFourDirection dropLabel) := by
  rw [chartDeflatedForm]
  show (1 - (1 / 6 : ℝ)) • _ - (1 / 6 : ℝ) • (_ - ((1 : ℝ) / (1 / 6 : ℝ)) • _) = _
  rw [smul_sub, smul_smul]
  norm_num
  abel

/-- The deflated form of the drop label `0` at the path `{1, 4, 5}` is positive semidefinite. -/
theorem chartDeflatedGapBound_uniform_OneFourFive :
    ChartDeflatedGapBound kFourDirection kFourUniformPoint.mass kFourUniformPoint.weight
      0 ({1, 4, 5} : Finset (Fin 6)) := by
  have hform : chartDeflatedForm kFourDirection kFourUniformPoint.mass
      kFourUniformPoint.weight 0 ({1, 4, 5} : Finset (Fin 6))
      = !![(3 : ℝ), 0, -4;
           0, 3, 1;
           -4, 1, 7] := by
    rw [chartDeflatedForm_kFourUniformPoint, directionChartGap, chartMassMatrix,
      show ({1, 4, 5} : Finset (Fin 6)) = insert 1 (insert 4 {5}) from rfl,
      Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
    ext rowIndex colIndex
    fin_cases rowIndex <;> fin_cases colIndex <;>
      norm_num [Fin.sum_univ_six, kFourUniformPoint, kFourDirection, atomMatrix,
        Matrix.vecMulVec_apply]
  rw [ChartDeflatedGapBound, hform]
  refine posSemidef_three_of_principalMinors ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · ext rowIndex colIndex
    fin_cases rowIndex <;> fin_cases colIndex <;> norm_num
  all_goals norm_num [Matrix.det_fin_three, Matrix.cons_val_two, Matrix.tail_cons,
    Matrix.head_cons, Matrix.cons_val_zero, Matrix.cons_val_one]

/-- The deflated form of the drop label `1` at the path `{0, 4, 5}` is positive semidefinite. -/
theorem chartDeflatedGapBound_uniform_ZeroFourFive :
    ChartDeflatedGapBound kFourDirection kFourUniformPoint.mass kFourUniformPoint.weight
      1 ({0, 4, 5} : Finset (Fin 6)) := by
  have hform : chartDeflatedForm kFourDirection kFourUniformPoint.mass
      kFourUniformPoint.weight 1 ({0, 4, 5} : Finset (Fin 6))
      = !![(3 : ℝ), -4, 0;
           -4, 7, 1;
           0, 1, 3] := by
    rw [chartDeflatedForm_kFourUniformPoint, directionChartGap, chartMassMatrix,
      show ({0, 4, 5} : Finset (Fin 6)) = insert 0 (insert 4 {5}) from rfl,
      Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
    ext rowIndex colIndex
    fin_cases rowIndex <;> fin_cases colIndex <;>
      norm_num [Fin.sum_univ_six, kFourUniformPoint, kFourDirection, atomMatrix,
        Matrix.vecMulVec_apply]
  rw [ChartDeflatedGapBound, hform]
  refine posSemidef_three_of_principalMinors ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · ext rowIndex colIndex
    fin_cases rowIndex <;> fin_cases colIndex <;> norm_num
  all_goals norm_num [Matrix.det_fin_three, Matrix.cons_val_two, Matrix.tail_cons,
    Matrix.head_cons, Matrix.cons_val_zero, Matrix.cons_val_one]

/-- The deflated form of the drop label `2` at the path `{0, 3, 5}` is positive semidefinite. -/
theorem chartDeflatedGapBound_uniform_ZeroThreeFive :
    ChartDeflatedGapBound kFourDirection kFourUniformPoint.mass kFourUniformPoint.weight
      2 ({0, 3, 5} : Finset (Fin 6)) := by
  have hform : chartDeflatedForm kFourDirection kFourUniformPoint.mass
      kFourUniformPoint.weight 2 ({0, 3, 5} : Finset (Fin 6))
      = !![(7 : ℝ), -4, 1;
           -4, 3, 0;
           1, 0, 3] := by
    rw [chartDeflatedForm_kFourUniformPoint, directionChartGap, chartMassMatrix,
      show ({0, 3, 5} : Finset (Fin 6)) = insert 0 (insert 3 {5}) from rfl,
      Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
    ext rowIndex colIndex
    fin_cases rowIndex <;> fin_cases colIndex <;>
      norm_num [Fin.sum_univ_six, kFourUniformPoint, kFourDirection, atomMatrix,
        Matrix.vecMulVec_apply]
  rw [ChartDeflatedGapBound, hform]
  refine posSemidef_three_of_principalMinors ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · ext rowIndex colIndex
    fin_cases rowIndex <;> fin_cases colIndex <;> norm_num
  all_goals norm_num [Matrix.det_fin_three, Matrix.cons_val_two, Matrix.tail_cons,
    Matrix.head_cons, Matrix.cons_val_zero, Matrix.cons_val_one]

/-- The deflated form of the drop label `3` at the path `{0, 2, 5}` is positive semidefinite. -/
theorem chartDeflatedGapBound_uniform_ZeroTwoFive :
    ChartDeflatedGapBound kFourDirection kFourUniformPoint.mass kFourUniformPoint.weight
      3 ({0, 2, 5} : Finset (Fin 6)) := by
  have hform : chartDeflatedForm kFourDirection kFourUniformPoint.mass
      kFourUniformPoint.weight 3 ({0, 2, 5} : Finset (Fin 6))
      = !![(3 : ℝ), -4, 1;
           -4, 7, -4;
           1, -4, 7] := by
    rw [chartDeflatedForm_kFourUniformPoint, directionChartGap, chartMassMatrix,
      show ({0, 2, 5} : Finset (Fin 6)) = insert 0 (insert 2 {5}) from rfl,
      Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
    ext rowIndex colIndex
    fin_cases rowIndex <;> fin_cases colIndex <;>
      norm_num [Fin.sum_univ_six, kFourUniformPoint, kFourDirection, atomMatrix,
        Matrix.vecMulVec_apply]
  rw [ChartDeflatedGapBound, hform]
  refine posSemidef_three_of_principalMinors ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · ext rowIndex colIndex
    fin_cases rowIndex <;> fin_cases colIndex <;> norm_num
  all_goals norm_num [Matrix.det_fin_three, Matrix.cons_val_two, Matrix.tail_cons,
    Matrix.head_cons, Matrix.cons_val_zero, Matrix.cons_val_one]

/-- The deflated form of the drop label `4` at the path `{0, 1, 5}` is positive semidefinite. -/
theorem chartDeflatedGapBound_uniform_ZeroOneFive2 :
    ChartDeflatedGapBound kFourDirection kFourUniformPoint.mass kFourUniformPoint.weight
      4 ({0, 1, 5} : Finset (Fin 6)) := by
  have hform : chartDeflatedForm kFourDirection kFourUniformPoint.mass
      kFourUniformPoint.weight 4 ({0, 1, 5} : Finset (Fin 6))
      = !![(7 : ℝ), -4, -4;
           -4, 3, 1;
           -4, 1, 7] := by
    rw [chartDeflatedForm_kFourUniformPoint, directionChartGap, chartMassMatrix,
      show ({0, 1, 5} : Finset (Fin 6)) = insert 0 (insert 1 {5}) from rfl,
      Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
    ext rowIndex colIndex
    fin_cases rowIndex <;> fin_cases colIndex <;>
      norm_num [Fin.sum_univ_six, kFourUniformPoint, kFourDirection, atomMatrix,
        Matrix.vecMulVec_apply]
  rw [ChartDeflatedGapBound, hform]
  refine posSemidef_three_of_principalMinors ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · ext rowIndex colIndex
    fin_cases rowIndex <;> fin_cases colIndex <;> norm_num
  all_goals norm_num [Matrix.det_fin_three, Matrix.cons_val_two, Matrix.tail_cons,
    Matrix.head_cons, Matrix.cons_val_zero, Matrix.cons_val_one]

/-- The deflated form of the drop label `5` at the path `{0, 1, 4}` is positive semidefinite. -/
theorem chartDeflatedGapBound_uniform_ZeroOneFour2 :
    ChartDeflatedGapBound kFourDirection kFourUniformPoint.mass kFourUniformPoint.weight
      5 ({0, 1, 4} : Finset (Fin 6)) := by
  have hform : chartDeflatedForm kFourDirection kFourUniformPoint.mass
      kFourUniformPoint.weight 5 ({0, 1, 4} : Finset (Fin 6))
      = !![(7 : ℝ), -4, -4;
           -4, 7, 1;
           -4, 1, 3] := by
    rw [chartDeflatedForm_kFourUniformPoint, directionChartGap, chartMassMatrix,
      show ({0, 1, 4} : Finset (Fin 6)) = insert 0 (insert 1 {4}) from rfl,
      Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
    ext rowIndex colIndex
    fin_cases rowIndex <;> fin_cases colIndex <;>
      norm_num [Fin.sum_univ_six, kFourUniformPoint, kFourDirection, atomMatrix,
        Matrix.vecMulVec_apply]
  rw [ChartDeflatedGapBound, hform]
  refine posSemidef_three_of_principalMinors ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · ext rowIndex colIndex
    fin_cases rowIndex <;> fin_cases colIndex <;> norm_num
  all_goals norm_num [Matrix.det_fin_three, Matrix.cons_val_two, Matrix.tail_cons,
    Matrix.head_cons, Matrix.cons_val_zero, Matrix.cons_val_one]

/-- **`Gtz.KFourDeflatedMassTreeSumTotal` IS FALSE.**  At `Gtz.kFourUniformPoint` every drop
label is avoided by a path whose deflated form is positive semidefinite, so the guard holds,
and whose Kirchhoff determinant is `-16`, so the conclusion fails. -/
theorem not_kFourDeflatedMassTreeSumTotal : ¬ KFourDeflatedMassTreeSumTotal := by
  intro htotal
  obtain ⟨dropLabel, hdrop⟩ := htotal kFourUniformPoint
  have key : ∀ tree : Finset (Fin 6), tree ∈ kFourSpanningTreeList → dropLabel ∉ tree →
      ChartDeflatedGapBound kFourDirection kFourUniformPoint.mass kFourUniformPoint.weight
        dropLabel tree →
      kFourMassTreeSum
          (signedGapWeight kFourUniformPoint.mass kFourUniformPoint.weight tree) = -16 →
      False := by
    intro tree hmem hnot hbound hsum
    have hconc := hdrop tree hmem hnot hbound
    rw [hsum] at hconc
    linarith
  fin_cases dropLabel
  · exact key {1, 4, 5} (by decide) (by decide) chartDeflatedGapBound_uniform_OneFourFive
      kFourUniformPoint_massTreeSum_pathOneFourFive
  · exact key {0, 4, 5} (by decide) (by decide) chartDeflatedGapBound_uniform_ZeroFourFive
      kFourUniformPoint_massTreeSum_pathZeroFourFive
  · exact key {0, 3, 5} (by decide) (by decide) chartDeflatedGapBound_uniform_ZeroThreeFive
      kFourUniformPoint_massTreeSum_pathZeroThreeFive
  · exact key {0, 2, 5} (by decide) (by decide) chartDeflatedGapBound_uniform_ZeroTwoFive
      kFourUniformPoint_massTreeSum_pathZeroTwoFive
  · exact key {0, 1, 5} (by decide) (by decide) chartDeflatedGapBound_uniform_ZeroOneFive2
      kFourUniformPoint_massTreeSum_pathZeroOneFive
  · exact key {0, 1, 4} (by decide) (by decide) chartDeflatedGapBound_uniform_ZeroOneFour2
      kFourUniformPoint_massTreeSum_pathZeroOneFour

/-! ## The third refutation -/

/-- **`Gtz.KFourRawSecondAndDetTotal` IS FALSE.**  At `Gtz.kFourBoostRefuterPoint` the label
of maximal trace boost is `1`, and every listed tree through it carries a negative Kirchhoff
determinant (`Gtz.kFourBoostRefuterPoint_massTreeSum_neg`).  The statement demands a tree
through the maximal-boost label with a positive determinant, so it fails.  This is the
`Total` reading of the refuted selection rule
`Gtz.not_kFourMaxTraceBoostEdgeHostsStrictTree`. -/
theorem not_kFourRawSecondAndDetTotal : ¬ KFourRawSecondAndDetTotal := by
  intro htotal
  obtain ⟨star, hmax, tree, hmem, hstar, _, hdet⟩ := htotal kFourBoostRefuterPoint
  -- The maximal-boost label at this point is `1`, and it is the ONLY one: at the five other
  -- labels the boost is strictly below the boost at `1`.
  have hstarOne : star = 1 := by
    have hle := hmax 1
    rcases fin_six_cases star with rfl | rfl | rfl | rfl | rfl | rfl
    · exfalso
      revert hle
      norm_num [kFourTraceBoost, kFourTraceAtomWeight_zero, kFourTraceAtomWeight_one,
        kFourBoostRefuterPoint, kFourBoostRefuterMass, kFourBoostRefuterWeight]
    · rfl
    · exfalso
      revert hle
      norm_num [kFourTraceBoost, kFourTraceAtomWeight_one, kFourTraceAtomWeight_two,
        kFourBoostRefuterPoint, kFourBoostRefuterMass, kFourBoostRefuterWeight]
    · exfalso
      revert hle
      norm_num [kFourTraceBoost, kFourTraceAtomWeight_one, kFourTraceAtomWeight_three,
        kFourBoostRefuterPoint, kFourBoostRefuterMass, kFourBoostRefuterWeight]
    · exfalso
      revert hle
      norm_num [kFourTraceBoost, kFourTraceAtomWeight_one, kFourTraceAtomWeight_four,
        kFourBoostRefuterPoint, kFourBoostRefuterMass, kFourBoostRefuterWeight]
    · exfalso
      revert hle
      norm_num [kFourTraceBoost, kFourTraceAtomWeight_one, kFourTraceAtomWeight_five,
        kFourBoostRefuterPoint, kFourBoostRefuterMass, kFourBoostRefuterWeight]
  rw [hstarOne] at hstar
  exact absurd hdet (not_lt.mpr (kFourBoostRefuterPoint_massTreeSum_neg tree hmem hstar).le)

end Gtz
