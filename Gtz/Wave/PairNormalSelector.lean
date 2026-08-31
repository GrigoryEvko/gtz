import Gtz.Wave.CircuitComplementSylvester

/-!
# Every pair plane is outread by one atom, from Parseval alone

Take any pair of atoms of a design of rank three and the normal of their plane.
The two atoms of the pair read that normal as zero, so Parseval says the whole
squared norm of the normal is carried by the OTHER atoms, weighted.  Those
weights sum to less than one, so the weighted average of their squared readings
exceeds the squared norm, and some single atom must exceed it.

    exists r outside the pair with  (1 - t_p - t_q) (g_r . n)^2  >=  n . n .

The statement uses no tie, no dominator, no primitivity and no chart.  It is the
selector the pair-covering question needs: for every pair of every design there
is a distinguished outside atom that stands above the pair plane, and the height
it stands at is bounded below by the complementary mass of the pair.
-/

namespace Gtz

open Matrix Finset

/-- **THE PAIR-NORMAL SELECTOR.**  Some atom outside a pair reads the pair's
plane normal at least as strongly as the normal's own squared norm divided by
the complementary mass of the pair. -/
theorem exists_reading_ge_of_pair_normal {m : ℕ} (hm : 2 < m)
    (D : WeightedDesign m 3) {left right : Fin m} (hne : left ≠ right) :
    ∃ outside : Fin m, outside ≠ left ∧ outside ≠ right
      ∧ bracketNormal (D.atom left) (D.atom right)
          ⬝ᵥ bracketNormal (D.atom left) (D.atom right)
        ≤ (1 - D.weight left - D.weight right)
          * (D.atom outside ⬝ᵥ bracketNormal (D.atom left) (D.atom right)) ^ 2 := by
  classical
  set normal := bracketNormal (D.atom left) (D.atom right) with hnormal
  set reading : Fin m → ℝ :=
    fun label => D.weight label * (D.atom label ⬝ᵥ normal) ^ 2 with hreading
  -- the two atoms of the pair read the normal as zero
  have hleftRead : D.atom left ⬝ᵥ normal = 0 := by
    rw [dotProduct_comm, hnormal]; exact bracketNormal_dotProduct_left _ _
  have hrightRead : D.atom right ⬝ᵥ normal = 0 := by
    rw [dotProduct_comm, hnormal]; exact bracketNormal_dotProduct_right _ _
  -- Parseval, with the pair's own contribution removed
  have hparseval : ∑ label, reading label = normal ⬝ᵥ normal := by
    have hbase := sum_weight_mul_reading_mul_reading D normal normal
    rw [← hbase]
    exact Finset.sum_congr rfl fun label _ => by rw [hreading]; ring
  have hpairSum : ∑ label ∈ ({left, right} : Finset (Fin m)), reading label = 0 := by
    rw [Finset.sum_pair hne, hreading]
    simp only [hleftRead, hrightRead]
    ring
  have hsplit := Finset.sum_add_sum_compl ({left, right} : Finset (Fin m)) reading
  rw [hpairSum, zero_add, hparseval] at hsplit
  -- the complementary mass
  have hmass : ∑ label ∈ ({left, right} : Finset (Fin m))ᶜ, D.weight label
      = 1 - D.weight left - D.weight right := by
    have hall := Finset.sum_add_sum_compl ({left, right} : Finset (Fin m)) D.weight
    rw [Finset.sum_pair hne, D.weight_sum_one] at hall
    linarith
  have hmassPos : 0 < 1 - D.weight left - D.weight right := by
    rw [← hmass]
    refine Finset.sum_pos (fun label _ => D.weight_pos label) ?_
    rw [← Finset.card_pos, Finset.card_compl, Finset.card_pair hne, Fintype.card_fin]
    omega
  -- the complement is nonempty
  have hnonempty : (({left, right} : Finset (Fin m))ᶜ).Nonempty := by
    rw [← Finset.card_pos, Finset.card_compl, Finset.card_pair hne, Fintype.card_fin]
    omega
  by_contra hnone
  push Not at hnone
  have hstrict : ∀ label ∈ (({left, right} : Finset (Fin m))ᶜ),
      (1 - D.weight left - D.weight right) * reading label
        < D.weight label * (normal ⬝ᵥ normal) := by
    intro label hlabel
    have hmem := Finset.mem_compl.mp hlabel
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    push Not at hmem
    have hbound := hnone label hmem.1 hmem.2
    rw [hreading]
    have hweight := D.weight_pos label
    nlinarith [hbound, hweight]
  have hsum := Finset.sum_lt_sum_of_nonempty hnonempty hstrict
  rw [← Finset.mul_sum, hsplit, ← Finset.sum_mul, hmass] at hsum
  linarith

/-- **A LEVERAGE FLOOR WITH NO TIE.**  The selected atom is heavy by the
complementary mass of the pair, whenever the pair is not parallel. -/
theorem exists_leverage_ge_of_pair_normal {m : ℕ} (hm : 2 < m)
    (D : WeightedDesign m 3) {left right : Fin m} (hne : left ≠ right)
    (hnormalNe : bracketNormal (D.atom left) (D.atom right) ≠ 0) :
    ∃ outside : Fin m, outside ≠ left ∧ outside ≠ right
      ∧ 1 ≤ (1 - D.weight left - D.weight right) * leverageOf (D.atom outside) := by
  obtain ⟨outside, hleft, hright, hbound⟩ :=
    exists_reading_ge_of_pair_normal hm D hne
  refine ⟨outside, hleft, hright, ?_⟩
  set normal := bracketNormal (D.atom left) (D.atom right) with hnormal
  have hnormPos : 0 < normal ⬝ᵥ normal := by
    rcases (dotProduct_self_nonneg normal).lt_or_eq with hpos | hzero
    · exact hpos
    · exact absurd (eq_zero_of_dotProduct_self_eq_zero hzero.symm) hnormalNe
  have hcauchy : (D.atom outside ⬝ᵥ normal) ^ 2
      ≤ leverageOf (D.atom outside) * (normal ⬝ᵥ normal) := by
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (D.atom outside) normal
    have hleft : D.atom outside ⬝ᵥ normal = ∑ index, D.atom outside index * normal index :=
      rfl
    have hlev : leverageOf (D.atom outside) = ∑ index, D.atom outside index ^ 2 := rfl
    have hnorm : normal ⬝ᵥ normal = ∑ index, normal index ^ 2 := by
      rw [dotProduct]
      exact Finset.sum_congr rfl fun index _ => by ring
    rw [hleft, hlev, hnorm]
    exact hcs
  have hmassPos : 0 < 1 - D.weight left - D.weight right := by
    by_contra hcon
    push Not at hcon
    nlinarith [sq_nonneg (D.atom outside ⬝ᵥ normal)]
  nlinarith [hbound, hcauchy, hnormPos, hmassPos]

/-! ## The cross block of Parseval at a pair plane -/

/-- **THE CROSS BLOCK VANISHES.**  Test Parseval against a plane direction and
the plane normal.  The two atoms of the pair read the normal as zero, so the
outside atoms alone carry the pairing, and that pairing is the inner product of
the two probes, which vanishes.

In words: over the atoms outside a pair, the heights above the pair plane and
the in-plane parts are uncorrelated in the weighted sense. -/
theorem sum_weight_mul_reading_mul_normal_eq_zero {m : ℕ} (D : WeightedDesign m 3)
    {left right : Fin m} (hne : left ≠ right) {probe : Fin 3 → ℝ}
    (hperp : probe ⬝ᵥ bracketNormal (D.atom left) (D.atom right) = 0) :
    ∑ label ∈ ({left, right} : Finset (Fin m))ᶜ,
      D.weight label * (D.atom label ⬝ᵥ probe)
        * (D.atom label ⬝ᵥ bracketNormal (D.atom left) (D.atom right)) = 0 := by
  classical
  set normal := bracketNormal (D.atom left) (D.atom right) with hnormal
  have hleftRead : D.atom left ⬝ᵥ normal = 0 := by
    rw [dotProduct_comm, hnormal]; exact bracketNormal_dotProduct_left _ _
  have hrightRead : D.atom right ⬝ᵥ normal = 0 := by
    rw [dotProduct_comm, hnormal]; exact bracketNormal_dotProduct_right _ _
  have hparseval := sum_weight_mul_reading_mul_reading D probe normal
  have hpairSum : ∑ label ∈ ({left, right} : Finset (Fin m)),
      D.weight label * (D.atom label ⬝ᵥ probe) * (D.atom label ⬝ᵥ normal) = 0 := by
    rw [Finset.sum_pair hne, hleftRead, hrightRead]
    ring
  have hsplit := Finset.sum_add_sum_compl ({left, right} : Finset (Fin m))
    (fun label => D.weight label * (D.atom label ⬝ᵥ probe) * (D.atom label ⬝ᵥ normal))
  rw [hpairSum, zero_add, hparseval, hperp] at hsplit
  exact hsplit

/-- **NO PAIR PLANE HOLDS THE WHOLE DESIGN.**  The selected atom reads the pair
normal strictly, so its bracket against the pair does not vanish.  Every
non-parallel pair therefore has an INDEPENDENT completion, which is what lets
the co-minor family speak about it. -/
theorem exists_independent_completion_of_pair {m : ℕ} (hm : 2 < m)
    (D : WeightedDesign m 3) {left right : Fin m} (hne : left ≠ right)
    (hnormalNe : bracketNormal (D.atom left) (D.atom right) ≠ 0) :
    ∃ outside : Fin m, outside ≠ left ∧ outside ≠ right
      ∧ tripleBracket (D.atom left) (D.atom right) (D.atom outside) ≠ 0 := by
  obtain ⟨outside, hleft, hright, hbound⟩ :=
    exists_reading_ge_of_pair_normal hm D hne
  refine ⟨outside, hleft, hright, ?_⟩
  set normal := bracketNormal (D.atom left) (D.atom right) with hnormal
  have hnormPos : 0 < normal ⬝ᵥ normal := by
    rcases (dotProduct_self_nonneg normal).lt_or_eq with hpos | hzero
    · exact hpos
    · exact absurd (eq_zero_of_dotProduct_self_eq_zero hzero.symm) hnormalNe
  have hreadNe : D.atom outside ⬝ᵥ normal ≠ 0 := by
    intro hzero
    rw [hzero] at hbound
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero] at hbound
    linarith
  rw [tripleBracket_eq_bracketNormal_dotProduct, ← hnormal]
  rwa [dotProduct_comm] at hreadNe

end Gtz
