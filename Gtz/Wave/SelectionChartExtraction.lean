/-
# Extracting the canonical selection chart parameters

Three elementary bridges turn classified boundary data into the parameters of
`SelectionStratumSemantic`:

1. positive class excesses have positive square-root coordinates `a,b,g`, and
   the cubic excess law transports to `a^2+b^2+g^2+1=4a^2b^2g^2`;
2. the two class-moment ratios force the three class means onto one ray
   `(ka,-kb,-kg)`;
3. two positive internal weights determine a split `r in (0,1)` and the
   unique mean/contrast decomposition.
-/
import Gtz.Wave.SelectionClassOrientation

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Gtz

/-- Positive class excesses admit the positive square-root gauge and transport
the cubic excess law. -/
theorem exists_selectionSqrtExcesses
    {firstExcess secondExcess thirdExcess : ℝ}
    (hfirst : 0 < firstExcess) (hsecond : 0 < secondExcess)
    (hthird : 0 < thirdExcess)
    (hexcess : 4*firstExcess*secondExcess*thirdExcess
      = firstExcess+secondExcess+thirdExcess+1) :
    ∃ a b g : ℝ, 0 < a ∧ 0 < b ∧ 0 < g
      ∧ a^2 = firstExcess ∧ b^2 = secondExcess ∧ g^2 = thirdExcess
      ∧ a^2+b^2+g^2+1 = 4*a^2*b^2*g^2 := by
  refine ⟨Real.sqrt firstExcess, Real.sqrt secondExcess, Real.sqrt thirdExcess,
    Real.sqrt_pos.2 hfirst, Real.sqrt_pos.2 hsecond, Real.sqrt_pos.2 hthird,
    ?_, ?_, ?_, ?_⟩
  · exact Real.sq_sqrt hfirst.le
  · exact Real.sq_sqrt hsecond.le
  · exact Real.sq_sqrt hthird.le
  · rw [Real.sq_sqrt hfirst.le, Real.sq_sqrt hsecond.le,
      Real.sq_sqrt hthird.le]
    nlinarith [hexcess]

/-- A cleared class-moment ratio becomes a ratio of the class means after the
class leverage laws are inserted. -/
theorem selectionMomentRatio_to_meanRatio
    {firstWeight secondWeight a b firstMoment secondMoment : ℝ}
    (hfirstWeight : 0 < firstWeight) (hsecondWeight : 0 < secondWeight)
    (ha : 0 < a)
    (hfirstClass : (2*a^2+1)*firstWeight = 1)
    (hsecondClass : (2*b^2+1)*secondWeight = 1)
    (hratio : (a*b)*(2*a^2+1)*firstMoment
      + a^2*(2*b^2+1)*secondMoment = 0) :
    b*(firstMoment/firstWeight) + a*(secondMoment/secondWeight) = 0 := by
  have hfirstNe : firstWeight ≠ 0 := ne_of_gt hfirstWeight
  have hsecondNe : secondWeight ≠ 0 := ne_of_gt hsecondWeight
  have haNe : a ≠ 0 := ne_of_gt ha
  have hcleared : a * firstWeight * secondWeight
      * (b*(firstMoment/firstWeight) + a*(secondMoment/secondWeight)) = 0 := by
    rw [div_eq_mul_inv, div_eq_mul_inv]
    field_simp [hfirstNe, hsecondNe]
    linear_combination firstWeight*secondWeight*hratio
      - a*b*firstMoment*secondWeight*hfirstClass
      - a^2*secondMoment*firstWeight*hsecondClass
  have hfactor : a*firstWeight*secondWeight ≠ 0 :=
    mul_ne_zero (mul_ne_zero haNe hfirstNe) hsecondNe
  exact (mul_eq_zero.mp hcleared).resolve_left hfactor

/-- **THE THREE CLASS MEANS LIE ON THE CANONICAL MOMENT RAY.** -/
theorem exists_selectionMomentScale
    {a b g firstMean secondMean thirdMean : ℝ}
    (ha : 0 < a)
    (hfirstSecond : b*firstMean + a*secondMean = 0)
    (hfirstThird : g*firstMean + a*thirdMean = 0) :
    ∃ k : ℝ, firstMean = k*a ∧ secondMean = -(k*b)
      ∧ thirdMean = -(k*g) := by
  let k : ℝ := firstMean/a
  have haNe : a ≠ 0 := ne_of_gt ha
  refine ⟨k, ?_, ?_, ?_⟩
  · dsimp only [k]
    field_simp [haNe]
  · dsimp only [k]
    field_simp [haNe]
    nlinarith [hfirstSecond]
  · dsimp only [k]
    field_simp [haNe]
    nlinarith [hfirstThird]

/-- **TWO POSITIVE INTERNAL WEIGHTS GIVE THE UNIQUE SPLIT CHART.** -/
theorem exists_twoWeight_readingSplit
    {firstWeight secondWeight total firstReading secondReading mean : ℝ}
    (hfirst : 0 < firstWeight) (hsecond : 0 < secondWeight)
    (htotal : firstWeight+secondWeight = total)
    (hmean : firstWeight*firstReading + secondWeight*secondReading = total*mean) :
    ∃ r contrast : ℝ, 0 < r ∧ r < 1
      ∧ firstReading = mean + (1-r)*contrast
      ∧ secondReading = mean - r*contrast := by
  have htotalPos : 0 < total := by linarith
  let r : ℝ := firstWeight/total
  let contrast : ℝ := firstReading-secondReading
  have hrPos : 0 < r := div_pos hfirst htotalPos
  have hrLt : r < 1 := by
    rw [div_lt_one htotalPos]
    linarith
  refine ⟨r, contrast, hrPos, hrLt, ?_, ?_⟩
  · dsimp only [r, contrast]
    have hmean' : firstWeight*firstReading + secondWeight*secondReading
        = (firstWeight+secondWeight)*mean := by rwa [htotal]
    rw [← htotal]
    field_simp [ne_of_gt (add_pos hfirst hsecond)]
    nlinarith [hmean']
  · dsimp only [r, contrast]
    have hmean' : firstWeight*firstReading + secondWeight*secondReading
        = (firstWeight+secondWeight)*mean := by rwa [htotal]
    rw [← htotal]
    field_simp [ne_of_gt (add_pos hfirst hsecond)]
    nlinarith [hmean']

end Gtz
