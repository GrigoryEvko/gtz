/-
# Semantic Gram chart for the `(3,1,1)` selection face

The three-member class occupies labels `0,1,2`; the singleton classes occupy
`3,4`.  The three large-class readings are shifted coordinates
`u_i-a*k`, while the singleton readings are `-b*k,-g*k`.

This module identifies the actual chart triple determinants with the two
quadratic families consumed by `SelectionThreeOneOneJaw`.
-/
import Gtz.Wave.SelectionThreeOneOneJaw

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 1600000

namespace Gtz

/-- Class pattern `(alpha alpha alpha)(beta)(gamma)`. -/
def threeOneOneClass : Fin 5 → Fin 3 := ![0, 0, 0, 1, 2]

/-- Embed an internal large-class index into the first three labels. -/
def threeOneOneAlphaLabel (index : Fin 3) : Fin 5 := ⟨index.val, by omega⟩

/-- The five axis readings; `value` is the shifted large-class reading. -/
def threeOneOneReading (a b g k : ℝ) (value : Fin 3 → ℝ) : Fin 5 → ℝ :=
  ![value 0-a*k, value 1-a*k, value 2-a*k, -(b*k), -(g*k)]

def threeOneOneFullExcess
    (a b g k : ℝ) (value : Fin 3 → ℝ) (label : Fin 5) : ℝ :=
  selectionStratumPlaneGram a b g
      (threeOneOneClass label) (threeOneOneClass label)
    - 1 + threeOneOneReading a b g k value label ^ 2

def threeOneOneFullPairing
    (a b g k : ℝ) (value : Fin 3 → ℝ) (left right : Fin 5) : ℝ :=
  selectionStratumPlaneGram a b g
      (threeOneOneClass left) (threeOneOneClass right)
    + threeOneOneReading a b g k value left
      * threeOneOneReading a b g k value right

def threeOneOneTripleDet
    (a b g k : ℝ) (value : Fin 3 → ℝ)
    (first second third : Fin 5) : ℝ :=
  tripleDetForm
    (threeOneOneFullExcess a b g k value first)
    (threeOneOneFullExcess a b g k value second)
    (threeOneOneFullExcess a b g k value third)
    (threeOneOneFullPairing a b g k value first second)
    (threeOneOneFullPairing a b g k value first third)
    (threeOneOneFullPairing a b g k value second third)

/-- Two alpha labels and beta give the pair-floor quadratic. -/
theorem threeOneOneTripleDet_alpha_alpha_beta
    (a b g k : ℝ) (value : Fin 3 → ℝ) (first second : Fin 3) :
    threeOneOneTripleDet a b g k value
        (threeOneOneAlphaLabel first) (threeOneOneAlphaLabel second) 3
      = -b^2*(2*value first*value second+k^2+1) := by
  fin_cases first <;> fin_cases second <;>
    simp [threeOneOneTripleDet, threeOneOneFullExcess,
      threeOneOneFullPairing, threeOneOneReading, threeOneOneClass,
      threeOneOneAlphaLabel, selectionStratumPlaneGram, Matrix.of_apply,
      tripleDetForm] <;> ring

/-- Two alpha labels and gamma carry the same pair-floor quadratic. -/
theorem threeOneOneTripleDet_alpha_alpha_gamma
    (a b g k : ℝ) (value : Fin 3 → ℝ) (first second : Fin 3) :
    threeOneOneTripleDet a b g k value
        (threeOneOneAlphaLabel first) (threeOneOneAlphaLabel second) 4
      = -g^2*(2*value first*value second+k^2+1) := by
  fin_cases first <;> fin_cases second <;>
    simp [threeOneOneTripleDet, threeOneOneFullExcess,
      threeOneOneFullPairing, threeOneOneReading, threeOneOneClass,
      threeOneOneAlphaLabel, selectionStratumPlaneGram, Matrix.of_apply,
      tripleDetForm] <;> ring

/-- One alpha label and both singletons give the common ceiling. -/
theorem threeOneOneTripleDet_alpha_beta_gamma
    (a b g k : ℝ) (value : Fin 3 → ℝ) (index : Fin 3) :
    threeOneOneTripleDet a b g k value (threeOneOneAlphaLabel index) 3 4
      = 4*a*b^2*g^2*(2*k*value index-a*(1+k^2)) := by
  fin_cases index <;>
    simp [threeOneOneTripleDet, threeOneOneFullExcess,
      threeOneOneFullPairing, threeOneOneReading, threeOneOneClass,
      threeOneOneAlphaLabel, selectionStratumPlaneGram, Matrix.of_apply,
      tripleDetForm] <;> ring

/-- **THE ACTUAL `(3,1,1)` CHART DETERMINANTS CLOSE THE CERTIFICATE.** -/
theorem threeOneOne_semantic_certificate_lt_one
    {a b g k : ℝ} (weight value : Fin 3 → ℝ)
    (ha : 0 < a) (hb : 0 < b) (hg : 0 < g) (hk : 0 ≤ k)
    (hweightPos : ∀ index, 0 < weight index)
    (hweightSum : ∑ index, weight index = 1)
    (hmean : ∑ index, weight index*value index = 2*a*k)
    (hdistinct : ∀ first second, first ≠ second → value first ≠ value second)
    (hdoubledRefusal : ∀ first second, first ≠ second →
      threeOneOneTripleDet a b g k value
        (threeOneOneAlphaLabel first) (threeOneOneAlphaLabel second) 3 ≤ 0)
    (honeEachRefusal : ∀ index,
      threeOneOneTripleDet a b g k value
        (threeOneOneAlphaLabel index) 3 4 ≤ 0) :
    3*k^2
        + 2*(∑ index, weight index*(value index-2*a*k)^2)/(2*a^2+1) < 1 := by
  have hdoubled : ∀ first second, first ≠ second →
      -b^2*(2*value first*value second+k^2+1) ≤ 0 := by
    intro first second hne
    rw [← threeOneOneTripleDet_alpha_alpha_beta]
    exact hdoubledRefusal first second hne
  have honeEach : ∀ index,
      4*a*b^2*g^2*(2*k*value index-a*(1+k^2)) ≤ 0 := by
    intro index
    rw [← threeOneOneTripleDet_alpha_beta_gamma]
    exact honeEachRefusal index
  exact threeOneOne_selection_certificate_lt_one_of_refusals
    weight value ha hb hg hk hweightPos hweightSum hmean hdistinct
    hdoubled honeEach

end Gtz
