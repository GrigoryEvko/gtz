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

/-! ## The general weighted floor -/

/-- **ONE ATOM OF A WEAK DOMINATOR CARRIES ITS PLANE NORMAL.**  Let `{p, q, w}`
dominate weakly and let `n` be the normal of the pair `{p, q}`.  Then the third
atom `w` carries, in the direction `n`, at least the whole weighted energy of
every other atom of the design.

No chart, no tie, no primitivity, no incidence.  The height law bounds the
reading of `w` below by the squared norm of `n`, and Parseval expands that
squared norm as the total weighted energy, of which `w` itself already supplies
`t_w` times its own reading. -/
theorem weighted_normal_floor_general {m : ℕ} (D : WeightedDesign m 3)
    {left right third : Fin m} (hlr : left ≠ right) (hlt : left ≠ third)
    (hrt : right ≠ third) (hdom : Dominates D {left, right, third}) :
    ∑ label ∈ Finset.univ.erase third,
        D.weight label
          * (D.atom label ⬝ᵥ bracketNormal (D.atom left) (D.atom right)) ^ 2
      ≤ (1 - D.weight third)
        * (D.atom third ⬝ᵥ bracketNormal (D.atom left) (D.atom right)) ^ 2 := by
  classical
  set normal := bracketNormal (D.atom left) (D.atom right) with hnormal
  have hleftRead : D.atom left ⬝ᵥ normal = 0 := by
    rw [dotProduct_comm, hnormal]; exact bracketNormal_dotProduct_left _ _
  have hrightRead : D.atom right ⬝ᵥ normal = 0 := by
    rw [dotProduct_comm, hnormal]; exact bracketNormal_dotProduct_right _ _
  have hheight := sq_reading_ge_of_dominates_of_orthogonal D hlr hlt hrt hdom
    hleftRead hrightRead
  have hparseval := sum_weight_mul_reading_mul_reading D normal normal
  have hsq : ∀ label : Fin m,
      D.weight label * (D.atom label ⬝ᵥ normal) * (D.atom label ⬝ᵥ normal)
        = D.weight label * (D.atom label ⬝ᵥ normal) ^ 2 := fun label => by ring
  simp only [hsq] at hparseval
  have hsplit : ∑ label, D.weight label * (D.atom label ⬝ᵥ normal) ^ 2
      = D.weight third * (D.atom third ⬝ᵥ normal) ^ 2
        + ∑ label ∈ Finset.univ.erase third,
            D.weight label * (D.atom label ⬝ᵥ normal) ^ 2 :=
    (Finset.add_sum_erase _ _ (Finset.mem_univ third)).symm
  rw [hsplit] at hparseval
  nlinarith [hheight, hparseval]

/-- Two atoms outside the dominator already saturate the floor of the third. -/
theorem weighted_normal_floor_pair {m : ℕ} (D : WeightedDesign m 3)
    {left right third first second : Fin m} (hlr : left ≠ right)
    (hlt : left ≠ third) (hrt : right ≠ third)
    (hft : first ≠ third) (hst : second ≠ third) (hfs : first ≠ second)
    (hdom : Dominates D {left, right, third}) :
    D.weight first
        * (D.atom first ⬝ᵥ bracketNormal (D.atom left) (D.atom right)) ^ 2
      + D.weight second
        * (D.atom second ⬝ᵥ bracketNormal (D.atom left) (D.atom right)) ^ 2
      ≤ (1 - D.weight third)
        * (D.atom third ⬝ᵥ bracketNormal (D.atom left) (D.atom right)) ^ 2 := by
  classical
  have hfull := weighted_normal_floor_general D hlr hlt hrt hdom
  have hsub : ({first, second} : Finset (Fin m)) ⊆ Finset.univ.erase third := by
    intro label hlabel
    simp only [Finset.mem_insert, Finset.mem_singleton] at hlabel
    rcases hlabel with rfl | rfl
    · exact Finset.mem_erase.mpr ⟨hft, Finset.mem_univ _⟩
    · exact Finset.mem_erase.mpr ⟨hst, Finset.mem_univ _⟩
  have hpartial : ∑ label ∈ ({first, second} : Finset (Fin m)),
        D.weight label
          * (D.atom label ⬝ᵥ bracketNormal (D.atom left) (D.atom right)) ^ 2
      ≤ ∑ label ∈ Finset.univ.erase third,
        D.weight label
          * (D.atom label ⬝ᵥ bracketNormal (D.atom left) (D.atom right)) ^ 2 :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub
      (fun label _ _ => mul_nonneg (D.weight_pos label).le (sq_nonneg _))
  rw [Finset.sum_pair hfs] at hpartial
  linarith

/-! ## Two dominating completions sharpen the floor -/

/-- **THE COUPLED FLOOR.**  If a pair has TWO weakly dominating completions, the
floor of each third atom improves from `1 - t` to `1 - t - t'`, and the other
completion drops out of the budget entirely.

The two general floors couple: each bounds the other's reading, and eliminating
one leaves exactly the complementary mass of the two completions. -/
theorem weighted_normal_floor_coupled {m : ℕ} (D : WeightedDesign m 3)
    {left right third other : Fin m} (hlr : left ≠ right) (hlt : left ≠ third)
    (hrt : right ≠ third) (hlo : left ≠ other) (hro : right ≠ other)
    (hto : third ≠ other)
    (hdomThird : Dominates D {left, right, third})
    (hdomOther : Dominates D {left, right, other}) :
    ∑ label ∈ (Finset.univ.erase third).erase other,
        D.weight label
          * (D.atom label ⬝ᵥ bracketNormal (D.atom left) (D.atom right)) ^ 2
      ≤ (1 - D.weight third - D.weight other)
        * (D.atom third ⬝ᵥ bracketNormal (D.atom left) (D.atom right)) ^ 2 := by
  classical
  set normal := bracketNormal (D.atom left) (D.atom right) with hnormal
  set reading : Fin m → ℝ :=
    fun label => D.weight label * (D.atom label ⬝ᵥ normal) ^ 2 with hreading
  have hfloorThird := weighted_normal_floor_general D hlr hlt hrt hdomThird
  have hfloorOther := weighted_normal_floor_general D hlr hlo hro hdomOther
  have hotherMem : other ∈ Finset.univ.erase third :=
    Finset.mem_erase.mpr ⟨Ne.symm hto, Finset.mem_univ _⟩
  have hthirdMem : third ∈ Finset.univ.erase other :=
    Finset.mem_erase.mpr ⟨hto, Finset.mem_univ _⟩
  have hsplitThird : ∑ label ∈ Finset.univ.erase third, reading label
      = reading other + ∑ label ∈ (Finset.univ.erase third).erase other, reading label :=
    (Finset.add_sum_erase _ _ hotherMem).symm
  have hsplitOther : ∑ label ∈ Finset.univ.erase other, reading label
      = reading third + ∑ label ∈ (Finset.univ.erase other).erase third, reading label :=
    (Finset.add_sum_erase _ _ hthirdMem).symm
  have hswap : (Finset.univ.erase other).erase third
      = (Finset.univ.erase third).erase other := by
    ext label
    simp only [Finset.mem_erase, Finset.mem_univ, and_true]
    tauto
  rw [hswap] at hsplitOther
  rw [hsplitThird] at hfloorThird
  rw [hsplitOther] at hfloorOther
  have hotherPos : 0 < 1 - D.weight other := by
    have hsum := D.weight_sum_one
    have hpos : 0 < D.weight third := D.weight_pos _
    have hle : D.weight other + D.weight third
        ≤ ∑ label, D.weight label := by
      rw [← Finset.sum_pair (Ne.symm hto)]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        (fun label _ _ => (D.weight_pos label).le)
    rw [hsum] at hle
    linarith
  have hreadThird : reading third
      = D.weight third * (D.atom third ⬝ᵥ normal) ^ 2 := rfl
  have hreadOther : reading other
      = D.weight other * (D.atom other ⬝ᵥ normal) ^ 2 := rfl
  rw [hreadOther] at hfloorThird
  rw [hreadThird] at hfloorOther
  have hscaledOther := mul_le_mul_of_nonneg_left hfloorOther (D.weight_pos other).le
  have hscaledThird := mul_le_mul_of_nonneg_left hfloorThird hotherPos.le
  nlinarith [hscaledOther, hscaledThird]

end Gtz
