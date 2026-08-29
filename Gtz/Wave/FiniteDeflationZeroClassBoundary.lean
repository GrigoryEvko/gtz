/-
# The zero-class boundary of finite heavy-atom deflation

The class-adapted `(2,2,1)` scan has one sharp escape: one rank-two class
total tends to zero.  After its divergent direction is eliminated, the
surviving nonzero pair class has total `A` and within-class split `alpha`.
For either member of that class, the squared horizontal and vertical
coordinates are

```
  X = (1 - A alpha) / (A (1-alpha) (2-A)),
  Z = (1 - A (1-alpha)) / (2 (1-alpha) (2-A)),
```

while the singleton has squared vertical coordinate

```
  H = (2-A) / (2 (1-A)).
```

At erased weight `t`, the mixed-triple refusal gives the radial cap

```
  C = (X + Z - (1-t)) / (X - (1-t)),
```

and the finite-rho refusal of the complementary base dominator gives the floor

```
  R = (X (H-(1-t)) - (1-t) (Z+H-(1-t)))
        / (t (X-(1-t))).
```

The apparent tangency is not exact.  Their difference is

```
  R - C = A / (2 (1-A) (X-(1-t))) > 0.
```

Thus the limiting zero-class face itself is empty, with a quadratic gap when
`X` diverges like `1/A`.  What remains is the finite positive-class collar,
not the boundary equality system.
-/
import Gtz.Wave.FiniteDeflationPairMinor

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 1600000

namespace Gtz

noncomputable def zeroClassHorizontalSq
    (classTotal split : ℝ) : ℝ :=
  (1 - classTotal * split) /
    (classTotal * (1 - split) * (2 - classTotal))

noncomputable def zeroClassVerticalSq
    (classTotal split : ℝ) : ℝ :=
  (1 - classTotal * (1 - split)) /
    (2 * (1 - split) * (2 - classTotal))

noncomputable def zeroClassSingletonSq (classTotal : ℝ) : ℝ :=
  (2 - classTotal) / (2 * (1 - classTotal))

noncomputable def zeroClassMixedCapThreshold
    (classTotal split insertWeight : ℝ) : ℝ :=
  (zeroClassHorizontalSq classTotal split
      + zeroClassVerticalSq classTotal split - (1 - insertWeight)) /
    (zeroClassHorizontalSq classTotal split - (1 - insertWeight))

noncomputable def zeroClassRhoThreshold
    (classTotal split insertWeight : ℝ) : ℝ :=
  (zeroClassHorizontalSq classTotal split
        * (zeroClassSingletonSq classTotal - (1 - insertWeight))
      - (1 - insertWeight)
        * (zeroClassVerticalSq classTotal split
          + zeroClassSingletonSq classTotal - (1 - insertWeight))) /
    (insertWeight
      * (zeroClassHorizontalSq classTotal split - (1 - insertWeight)))

theorem zeroClassHorizontalSq_sub_one_eq
    {classTotal split : ℝ}
    (hclassPos : 0 < classTotal) (hclassLt : classTotal < 1)
    (_hsplitPos : 0 < split) (hsplitLt : split < 1) :
    zeroClassHorizontalSq classTotal split - 1
      = ((1 - classTotal) * (1 - classTotal * (1 - split))) /
          (classTotal * (1 - split) * (2 - classTotal)) := by
  have hclassNe : classTotal ≠ 0 := hclassPos.ne'
  have hsplitNe : 1 - split ≠ 0 := by linarith
  have htwoNe : 2 - classTotal ≠ 0 := by linarith
  rw [zeroClassHorizontalSq]
  field_simp [hclassNe, hsplitNe, htwoNe]
  ring

theorem one_lt_zeroClassHorizontalSq
    {classTotal split : ℝ}
    (hclassPos : 0 < classTotal) (hclassLt : classTotal < 1)
    (hsplitPos : 0 < split) (hsplitLt : split < 1) :
    1 < zeroClassHorizontalSq classTotal split := by
  have hsplitComplPos : 0 < 1 - split := by linarith
  have htwoPos : 0 < 2 - classTotal := by linarith
  have hprodLt : classTotal * (1 - split) < 1 := calc
    classTotal * (1 - split) < 1 * (1 - split) :=
      mul_lt_mul_of_pos_right hclassLt hsplitComplPos
    _ < 1 := by linarith
  have hnumPos : 0 < (1 - classTotal) *
      (1 - classTotal * (1 - split)) :=
    mul_pos (by linarith) (by linarith)
  have hdenomPos : 0 < classTotal * (1 - split) * (2 - classTotal) :=
    mul_pos (mul_pos hclassPos hsplitComplPos) htwoPos
  rw [← sub_pos]
  rw [zeroClassHorizontalSq_sub_one_eq
    hclassPos hclassLt hsplitPos hsplitLt]
  exact div_pos hnumPos hdenomPos

theorem zeroClassHorizontalSq_sub_surviving_pos
    {classTotal split insertWeight : ℝ}
    (hclassPos : 0 < classTotal) (hclassLt : classTotal < 1)
    (hsplitPos : 0 < split) (hsplitLt : split < 1)
    (hweightPos : 0 < insertWeight) :
    0 < zeroClassHorizontalSq classTotal split - (1 - insertWeight) := by
  have hx := one_lt_zeroClassHorizontalSq
    hclassPos hclassLt hsplitPos hsplitLt
  linarith

/-- **THE EXACT ZERO-CLASS RHO/CAP GAP.** -/
theorem zeroClassRhoThreshold_sub_mixedCap_eq
    {classTotal split insertWeight : ℝ}
    (hclassPos : 0 < classTotal) (hclassLt : classTotal < 1)
    (hsplitPos : 0 < split) (hsplitLt : split < 1)
    (hweightPos : 0 < insertWeight) :
    zeroClassRhoThreshold classTotal split insertWeight
        - zeroClassMixedCapThreshold classTotal split insertWeight
      = classTotal /
          (2 * (1 - classTotal)
            * (zeroClassHorizontalSq classTotal split - (1 - insertWeight))) := by
  have hclassNe : classTotal ≠ 0 := hclassPos.ne'
  have hclassSlackNe : 1 - classTotal ≠ 0 := by linarith
  have hsplitNe : 1 - split ≠ 0 := by linarith
  have htwoNe : 2 - classTotal ≠ 0 := by linarith
  have hweightNe : insertWeight ≠ 0 := hweightPos.ne'
  have hxNe : zeroClassHorizontalSq classTotal split - (1 - insertWeight) ≠ 0 :=
    (zeroClassHorizontalSq_sub_surviving_pos
      hclassPos hclassLt hsplitPos hsplitLt hweightPos).ne'
  rw [zeroClassRhoThreshold, zeroClassMixedCapThreshold,
    zeroClassHorizontalSq, zeroClassVerticalSq, zeroClassSingletonSq]
  field_simp [hclassNe, hclassSlackNe, hsplitNe, htwoNe, hweightNe, hxNe]
  ring

theorem zeroClassMixedCapThreshold_lt_rhoThreshold
    {classTotal split insertWeight : ℝ}
    (hclassPos : 0 < classTotal) (hclassLt : classTotal < 1)
    (hsplitPos : 0 < split) (hsplitLt : split < 1)
    (hweightPos : 0 < insertWeight) :
    zeroClassMixedCapThreshold classTotal split insertWeight
      < zeroClassRhoThreshold classTotal split insertWeight := by
  have hxPos := zeroClassHorizontalSq_sub_surviving_pos
    hclassPos hclassLt hsplitPos hsplitLt hweightPos
  have hdenomPos : 0 < 2 * (1 - classTotal)
      * (zeroClassHorizontalSq classTotal split - (1 - insertWeight)) :=
    mul_pos (mul_pos (by norm_num) (by linarith)) hxPos
  rw [← sub_pos]
  rw [zeroClassRhoThreshold_sub_mixedCap_eq
    hclassPos hclassLt hsplitPos hsplitLt hweightPos]
  exact div_pos hclassPos hdenomPos

/-- No radial square can simultaneously pay the finite-rho floor and obey the
mixed-triple cap on the zero-class boundary. -/
theorem not_exists_zeroClassRadial_between_rho_and_cap
    {classTotal split insertWeight : ℝ}
    (hclassPos : 0 < classTotal) (hclassLt : classTotal < 1)
    (hsplitPos : 0 < split) (hsplitLt : split < 1)
    (hweightPos : 0 < insertWeight) :
    ¬ ∃ radialSq : ℝ,
        zeroClassRhoThreshold classTotal split insertWeight ≤ radialSq
          ∧ radialSq ≤ zeroClassMixedCapThreshold classTotal split insertWeight := by
  intro hexists
  obtain ⟨radialSq, hrho, hcap⟩ := hexists
  have hstrict := zeroClassMixedCapThreshold_lt_rhoThreshold
    hclassPos hclassLt hsplitPos hsplitLt hweightPos
  linarith

end Gtz
