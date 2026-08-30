/-
# Explicit null rows of the three sharp class-reading block types

After clearing the common Cramer factor

```
  scale = a^2 (16 b^2 g^2 - 1),
```

the canonical sharp co-reading gap has only three block types.  Their null
rows are unexpectedly small:

```
  one each:          ( 2abg,   g,    b )
  beta,beta,gamma:  (-2bg,  -2bg,   1 )
  beta,gamma,gamma: ( 1,    -2bg, -2bg)
```

The identities are polynomial and require no positivity or class-surface
hypothesis.  They are the exact rows used by the dead-face elimination.
-/
import Gtz.Wave.FiveThreeSharpGapFactorization

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 3200000

namespace Gtz

open Matrix

noncomputable def selectionClassReadingScale (a b g : ℝ) : ℝ :=
  a^2*(16*b^2*g^2-1)

noncomputable def selectionClassReadingAA (a b g : ℝ) : ℝ :=
  16*a^2*b^2*g^2-a^2-2*b^2-2*g^2-1

noncomputable def selectionClassReadingAB (a b g : ℝ) : ℝ :=
  a*b*(4*g^2+1)

noncomputable def selectionClassReadingAG (a b g : ℝ) : ℝ :=
  a*g*(4*b^2+1)

noncomputable def selectionClassReadingBB (a b g : ℝ) : ℝ :=
  a^2*(8*b^2*g^2-1)

noncomputable def selectionClassReadingBG (a b g : ℝ) : ℝ :=
  -(2*a^2*b*g)

/-- Cleared co-reading gap on one representative of each class. -/
noncomputable def selectionClassClearedOneEachGap (a b g : ℝ) :
    Matrix (Fin 3) (Fin 3) ℝ :=
  ![![selectionClassReadingScale a b g - selectionClassReadingAA a b g,
      -selectionClassReadingAB a b g, -selectionClassReadingAG a b g],
    ![-selectionClassReadingAB a b g,
      selectionClassReadingScale a b g - selectionClassReadingBB a b g,
      -selectionClassReadingBG a b g],
    ![-selectionClassReadingAG a b g, -selectionClassReadingBG a b g,
      selectionClassReadingScale a b g - selectionClassReadingBB a b g]]

/-- Cleared co-reading gap on two beta slots and one gamma slot. -/
noncomputable def selectionClassClearedDoubleBetaGap (a b g : ℝ) :
    Matrix (Fin 3) (Fin 3) ℝ :=
  ![![selectionClassReadingScale a b g - selectionClassReadingBB a b g,
      -selectionClassReadingBB a b g, -selectionClassReadingBG a b g],
    ![-selectionClassReadingBB a b g,
      selectionClassReadingScale a b g - selectionClassReadingBB a b g,
      -selectionClassReadingBG a b g],
    ![-selectionClassReadingBG a b g, -selectionClassReadingBG a b g,
      selectionClassReadingScale a b g - selectionClassReadingBB a b g]]

/-- Cleared co-reading gap on one beta slot and two gamma slots. -/
noncomputable def selectionClassClearedDoubleGammaGap (a b g : ℝ) :
    Matrix (Fin 3) (Fin 3) ℝ :=
  ![![selectionClassReadingScale a b g - selectionClassReadingBB a b g,
      -selectionClassReadingBG a b g, -selectionClassReadingBG a b g],
    ![-selectionClassReadingBG a b g,
      selectionClassReadingScale a b g - selectionClassReadingBB a b g,
      -selectionClassReadingBB a b g],
    ![-selectionClassReadingBG a b g, -selectionClassReadingBB a b g,
      selectionClassReadingScale a b g - selectionClassReadingBB a b g]]

noncomputable def selectionClassOneEachNull (a b g : ℝ) : Fin 3 → ℝ :=
  ![2*a*b*g, g, b]

noncomputable def selectionClassDoubleBetaNull (_a b g : ℝ) : Fin 3 → ℝ :=
  ![-(2*b*g), -(2*b*g), 1]

noncomputable def selectionClassDoubleGammaNull (_a b g : ℝ) : Fin 3 → ℝ :=
  ![1, -(2*b*g), -(2*b*g)]

/-- **THE ONE-OF-EACH NULL ROW.** -/
theorem selectionClassClearedOneEachGap_mulVec_null (a b g : ℝ) :
    selectionClassClearedOneEachGap a b g
        *ᵥ selectionClassOneEachNull a b g = 0 := by
  funext slot
  fin_cases slot <;>
    simp [selectionClassClearedOneEachGap, selectionClassOneEachNull,
      selectionClassReadingScale, selectionClassReadingAA,
      selectionClassReadingAB, selectionClassReadingAG,
      selectionClassReadingBB, selectionClassReadingBG,
      Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;> ring

/-- **THE DOUBLE-BETA NULL ROW.** -/
theorem selectionClassClearedDoubleBetaGap_mulVec_null (a b g : ℝ) :
    selectionClassClearedDoubleBetaGap a b g
        *ᵥ selectionClassDoubleBetaNull a b g = 0 := by
  funext slot
  fin_cases slot <;>
    simp [selectionClassClearedDoubleBetaGap, selectionClassDoubleBetaNull,
      selectionClassReadingScale, selectionClassReadingBB,
      selectionClassReadingBG, Matrix.mulVec, dotProduct,
      Fin.sum_univ_three] <;> ring

/-- **THE DOUBLE-GAMMA NULL ROW.** -/
theorem selectionClassClearedDoubleGammaGap_mulVec_null (a b g : ℝ) :
    selectionClassClearedDoubleGammaGap a b g
        *ᵥ selectionClassDoubleGammaNull a b g = 0 := by
  funext slot
  fin_cases slot <;>
    simp [selectionClassClearedDoubleGammaGap, selectionClassDoubleGammaNull,
      selectionClassReadingScale, selectionClassReadingBB,
      selectionClassReadingBG, Matrix.mulVec, dotProduct,
      Fin.sum_univ_three] <;> ring

end Gtz
