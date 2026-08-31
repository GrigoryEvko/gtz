import Gtz.Wave.NullExchangeFloor

/-!
# The weighted floor of a plane normal

The height law says a circuit atom reads its opposite plane normal at least as
strongly as the normal's own norm.  Parseval says more.  Only three of the six
atoms of a `K4` circuit incidence read a plane normal at all: the base atom
opposite that plane and the two circuit atoms that do not lie in it.  So the
squared norm of the normal is an exact three-term weighted sum, and the height
law turns that identity into a floor with weights:

    (1 - t_x) (g_x . n)^2  >=  t_a (g_a . n)^2 .

The measurement that motivated this is unambiguous: the weight factors are
essential.  Without them the ratio law of the complement determinant fails on
almost every sampled point of the branch-three variety.
-/

namespace Gtz

open Matrix Finset

/-- **PARSEVAL AT A PLANE NORMAL HAS ONLY THREE TERMS.**  The two base atoms of
the plane and the circuit atom inside it read the normal as zero. -/
theorem sq_norm_normal_eq_three_readings (D : WeightedDesign 6 3)
    {baseA baseB baseC circuitAB circuitAC circuitBC : Fin 6}
    (hAx : baseA ≠ circuitAB) (hAy : baseA ≠ circuitAC)
    (hxy : circuitAB ≠ circuitAC)
    (hcompl : ({baseA, baseB, baseC} : Finset (Fin 6))ᶜ
      = {circuitAB, circuitAC, circuitBC})
    {normal : Fin 3 → ℝ}
    (hbaseB : D.atom baseB ⬝ᵥ normal = 0) (hbaseC : D.atom baseC ⬝ᵥ normal = 0)
    (hinPlane : D.atom circuitBC ⬝ᵥ normal = 0) :
    normal ⬝ᵥ normal
      = D.weight baseA * (D.atom baseA ⬝ᵥ normal) ^ 2
        + D.weight circuitAB * (D.atom circuitAB ⬝ᵥ normal) ^ 2
        + D.weight circuitAC * (D.atom circuitAC ⬝ᵥ normal) ^ 2 := by
  classical
  have hparseval := sum_weight_mul_reading_mul_reading D normal normal
  have hsq : ∀ label : Fin 6,
      D.weight label * (D.atom label ⬝ᵥ normal) * (D.atom label ⬝ᵥ normal)
        = D.weight label * (D.atom label ⬝ᵥ normal) ^ 2 := fun label => by ring
  simp only [hsq] at hparseval
  rw [← hparseval]
  have hmem : ∀ label : Fin 6, label ∈ ({baseA, baseB, baseC} : Finset (Fin 6))
      ∨ label ∈ ({circuitAB, circuitAC, circuitBC} : Finset (Fin 6)) := by
    intro label
    by_cases hcase : label ∈ ({baseA, baseB, baseC} : Finset (Fin 6))
    · exact Or.inl hcase
    · exact Or.inr (hcompl ▸ Finset.mem_compl.mpr hcase)
  have hvanish : ∀ label : Fin 6, label ≠ baseA → label ≠ circuitAB →
      label ≠ circuitAC → D.weight label * (D.atom label ⬝ᵥ normal) ^ 2 = 0 := by
    intro label hA hx hy
    rcases hmem label with hin | hin <;>
      simp only [Finset.mem_insert, Finset.mem_singleton] at hin
    · rcases hin with rfl | rfl | rfl
      · exact absurd rfl hA
      · rw [hbaseB]; ring
      · rw [hbaseC]; ring
    · rcases hin with rfl | rfl | rfl
      · exact absurd rfl hx
      · exact absurd rfl hy
      · rw [hinPlane]; ring
  rw [← Finset.sum_subset (Finset.subset_univ
    ({baseA, circuitAB, circuitAC} : Finset (Fin 6))) (fun label _ hlabel => ?_)]
  · rw [Finset.sum_insert (by simp [hAx, hAy]),
      Finset.sum_insert (by simp [hxy]), Finset.sum_singleton]
    ring
  · simp only [Finset.mem_insert, Finset.mem_singleton] at hlabel
    push Not at hlabel
    exact hvanish label hlabel.1 hlabel.2.1 hlabel.2.2

/-- **THE WEIGHTED FLOOR OF A PLANE NORMAL.**  The height law and the three-term
Parseval identity combine: the circuit atom outreads the opposite base atom by
the weight ratio, and the base weight is paid in full. -/
theorem weighted_normal_floor (D : WeightedDesign 6 3)
    {baseA baseB baseC circuitAB circuitAC circuitBC : Fin 6}
    (hBC : baseB ≠ baseC) (hBx : baseB ≠ circuitAB) (hCx : baseC ≠ circuitAB)
    (hAx : baseA ≠ circuitAB) (hAy : baseA ≠ circuitAC)
    (hxy : circuitAB ≠ circuitAC)
    (hcompl : ({baseA, baseB, baseC} : Finset (Fin 6))ᶜ
      = {circuitAB, circuitAC, circuitBC})
    (hplaneBC : tripleBracket (D.atom baseB) (D.atom baseC) (D.atom circuitBC) = 0)
    (hfanBCx : Dominates D {baseB, baseC, circuitAB}) :
    D.weight baseA
        * (D.atom baseA ⬝ᵥ bracketNormal (D.atom baseB) (D.atom baseC)) ^ 2
      ≤ (1 - D.weight circuitAB)
        * (D.atom circuitAB ⬝ᵥ bracketNormal (D.atom baseB) (D.atom baseC)) ^ 2 := by
  set normal := bracketNormal (D.atom baseB) (D.atom baseC) with hnormal
  have hbaseB : D.atom baseB ⬝ᵥ normal = 0 := by
    rw [dotProduct_comm, hnormal]; exact bracketNormal_dotProduct_left _ _
  have hbaseC : D.atom baseC ⬝ᵥ normal = 0 := by
    rw [dotProduct_comm, hnormal]; exact bracketNormal_dotProduct_right _ _
  have hinPlane : D.atom circuitBC ⬝ᵥ normal = 0 := by
    rw [dotProduct_comm, hnormal, ← tripleBracket_eq_bracketNormal_dotProduct]
    exact hplaneBC
  have hheight := sq_reading_ge_of_dominates_of_orthogonal D hBC hBx hCx hfanBCx
    hbaseB hbaseC
  have hthree := sq_norm_normal_eq_three_readings D hAx hAy hxy hcompl hbaseB
    hbaseC hinPlane
  have hother : 0 ≤ D.weight circuitAC
      * (D.atom circuitAC ⬝ᵥ normal) ^ 2 :=
    mul_nonneg (D.weight_pos _).le (sq_nonneg _)
  nlinarith [hheight, hthree, hother]

end Gtz
