/-
# The three-light corner of class 220: the exact limit object and the fixed-chart law

The class-220 value tends to zero at the three-light corner of the weight simplex. The limit chart
has six rows in `ℝ³`:

* three HEAVY rows `((√2/3) cos ψ, (√2/3) sin ψ, 1/√3)` at `ψ = 0, 2π/3, 4π/3`, with share `5/9`;
* three LIGHT rows `(2/3)(cos θ, sin θ, 0)` at `θ = 0, π/3, 2π/3`, with share `4/9`.

The light rows lie in the plane `z = 0`. The limit weights are `1/3` on each heavy row and `0` on
each light row.

## The results

* `Gtz.threeLightCorner_parseval`: the six rows are a Parseval frame of `ℝ³`.
* `Gtz.threeLightCorner_heavy_gram`: the heavy Gram block is `I/3 + (2/9) J`.
* `Gtz.threeLightCorner_light_dependency`: the light rows satisfy `r₃ - r₄ + r₅ = 0`, so the
  light triple is singular at every weight.
* `Gtz.threeLightCorner_heavy_normal_sq`: each heavy row has the squared normal component `1/3`,
  the heavy limit weight. This is the tight condition of the nine triples with two light rows.
* `Gtz.threeLightCorner_fixedChart_law`: at the fixed chart, with the weights `1/3 - w` on the
  heavy rows, the heavy block minus the weights is `w I + (2/9) J`. So its least eigenvalue is
  `w`, and the heavy triple dominates with the margin `w` along the whole ray.
-/
import Mathlib

namespace Gtz

/-- The six rows of the limit chart of the three-light corner. The rows `0, 1, 2` are the heavy
rows and the rows `3, 4, 5` are the light rows. -/
noncomputable def threeLightCornerRow : Fin 6 → Fin 3 → ℝ :=
  ![![Real.sqrt 2 / 3, 0, Real.sqrt 3 / 3],
    ![-(Real.sqrt 2 / 6), Real.sqrt 2 * Real.sqrt 3 / 6, Real.sqrt 3 / 3],
    ![-(Real.sqrt 2 / 6), -(Real.sqrt 2 * Real.sqrt 3 / 6), Real.sqrt 3 / 3],
    ![2 / 3, 0, 0],
    ![1 / 3, Real.sqrt 3 / 3, 0],
    ![-(1 / 3), Real.sqrt 3 / 3, 0]]

/-- The squares of the two radicals. -/
private theorem threeLightCorner_sqrt_sq :
    Real.sqrt 2 ^ 2 = 2 ∧ Real.sqrt 3 ^ 2 = 3 :=
  ⟨Real.sq_sqrt (by norm_num), Real.sq_sqrt (by norm_num)⟩

/-- **THE PARSEVAL IDENTITY.** The six rows of the limit chart are a Parseval frame of `ℝ³`. -/
theorem threeLightCorner_parseval (i j : Fin 3) :
    ∑ c, threeLightCornerRow c i * threeLightCornerRow c j = if i = j then 1 else 0 := by
  obtain ⟨h2, h3⟩ := threeLightCorner_sqrt_sq
  fin_cases i <;> fin_cases j <;>
    simp [Fin.sum_univ_succ, threeLightCornerRow] <;> nlinarith [h2, h3]

/-- The dot product of two rows of the limit chart. -/
noncomputable def threeLightCornerDot (c d : Fin 6) : ℝ :=
  ∑ i, threeLightCornerRow c i * threeLightCornerRow d i

/-- **THE HEAVY BLOCK.** The Gram block of the three heavy rows is `I/3 + (2/9) J`: the diagonal
is `5/9` and every other entry is `2/9`. -/
theorem threeLightCorner_heavy_gram (a b : Fin 3) :
    threeLightCornerDot (Fin.castLE (by norm_num) a) (Fin.castLE (by norm_num) b)
      = if a = b then 5 / 9 else 2 / 9 := by
  obtain ⟨h2, h3⟩ := threeLightCorner_sqrt_sq
  fin_cases a <;> fin_cases b <;>
    simp [threeLightCornerDot, Fin.sum_univ_succ, threeLightCornerRow] <;> nlinarith [h2, h3]

/-- **THE LIGHT ROWS ARE DEPENDENT.** The three light rows satisfy `r₃ - r₄ + r₅ = 0`, so the
light triple is singular. -/
theorem threeLightCorner_light_dependency :
    threeLightCornerRow 3 - threeLightCornerRow 4 + threeLightCornerRow 5 = 0 := by
  funext i
  fin_cases i <;> simp [threeLightCornerRow]
  ring

/-- **THE NORMAL COMPONENT OF A HEAVY ROW.** Each heavy row has the squared component `1/3` on the
normal `e₃` of the light plane. This equals the heavy limit weight, which is the tight condition
of the nine triples with two light rows. -/
theorem threeLightCorner_heavy_normal_sq (h : Fin 3) :
    threeLightCornerRow (Fin.castLE (by norm_num) h) 2 ^ 2 = 1 / 3 := by
  obtain ⟨_, h3⟩ := threeLightCorner_sqrt_sq
  fin_cases h <;> simp [threeLightCornerRow] <;> nlinarith [h3]

/-- **THE FIXED-CHART LAW.** With the weights `1/3 - w` on the heavy rows, the heavy block minus
the weights is `w I + (2/9) J`. The quadratic form of this block at `v` is
`w |v|² + (2/9) (v₀ + v₁ + v₂)²`. -/
theorem threeLightCorner_fixedChart_law (w : ℝ) (v : Fin 3 → ℝ) :
    ∑ a, ∑ b, v a * v b * threeLightCornerDot (Fin.castLE (by norm_num) a)
        (Fin.castLE (by norm_num) b) - (1 / 3 - w) * ∑ a, v a ^ 2
      = w * ∑ a, v a ^ 2 + 2 / 9 * (∑ a, v a) ^ 2 := by
  simp only [threeLightCorner_heavy_gram, Fin.sum_univ_succ, Fin.sum_univ_zero]
  simp
  ring

/-- **THE HEAVY TRIPLE KEEPS THE MARGIN `w`.** The quadratic form of the heavy block minus the
weights is at least `w |v|²`, with equality on the vectors with zero sum. -/
theorem threeLightCorner_fixedChart_margin (w : ℝ) (v : Fin 3 → ℝ) :
    w * ∑ a, v a ^ 2 ≤ ∑ a, ∑ b, v a * v b * threeLightCornerDot (Fin.castLE (by norm_num) a)
        (Fin.castLE (by norm_num) b) - (1 / 3 - w) * ∑ a, v a ^ 2 := by
  rw [threeLightCorner_fixedChart_law]
  nlinarith [sq_nonneg (∑ a, v a)]

end Gtz
