/-
# Canonical orientation of the three rank-two classes

The classified planar Gram supplies positive square-root excesses `a,b,g`,
pairing squares `(c12)^2=a^2b^2` cyclically, and negative oriented product
`c12 c13 c23=-a^2b^2g^2`.  Independent sign flips of the beta and gamma
classes put the pairings in the canonical gauge used by
`SelectionStratumSemantic`:

```
  c12 = ab,   c13 = ag,   c23 = -bg.
```

The signs require no choice or case split: they are the ratios `c12/(ab)` and
`c13/(ag)`, whose squares are one.
-/
import Gtz.Wave.SelectionStratumSemantic

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Gtz

/-- **THE THREE CLASS PAIRINGS HAVE THE CANONICAL SIGN GAUGE.** -/
theorem exists_selectionClass_orientation
    {a b g c12 c13 c23 : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hg : 0 < g)
    (h12 : c12^2 = a^2*b^2)
    (h13 : c13^2 = a^2*g^2)
    (hproduct : c12*c13*c23 = -(a^2*b^2*g^2)) :
    ∃ signBeta signGamma : ℝ,
      signBeta^2 = 1 ∧ signGamma^2 = 1
        ∧ signBeta*c12 = a*b ∧ signGamma*c13 = a*g
        ∧ signBeta*signGamma*c23 = -(b*g) := by
  let signBeta : ℝ := c12/(a*b)
  let signGamma : ℝ := c13/(a*g)
  have haNe : a ≠ 0 := ne_of_gt ha
  have hbNe : b ≠ 0 := ne_of_gt hb
  have hgNe : g ≠ 0 := ne_of_gt hg
  have habNe : a*b ≠ 0 := mul_ne_zero haNe hbNe
  have hagNe : a*g ≠ 0 := mul_ne_zero haNe hgNe
  refine ⟨signBeta, signGamma, ?_, ?_, ?_, ?_, ?_⟩
  · dsimp only [signBeta]
    rw [div_pow]
    field_simp [habNe]
    nlinarith [h12]
  · dsimp only [signGamma]
    rw [div_pow]
    field_simp [hagNe]
    nlinarith [h13]
  · dsimp only [signBeta]
    field_simp [habNe]
    nlinarith [h12]
  · dsimp only [signGamma]
    field_simp [hagNe]
    nlinarith [h13]
  · dsimp only [signBeta, signGamma]
    field_simp [haNe, hbNe, hgNe]
    nlinarith [hproduct]

end Gtz
