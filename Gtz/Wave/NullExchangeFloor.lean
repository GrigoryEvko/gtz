import Gtz.Wave.CircuitComplementSylvester
import Gtz.Design.MarginTransfer

/-!
# The exchange floor at a null direction

A weak dominator that stays a weak dominator after one atom is exchanged cannot
lose reading at its own null direction.  The gap of the exchanged set differs
from the gap of the original set by one squared reading in and one out, and the
original form vanishes at the null direction, so the entering atom reads that
direction at least as strongly as the leaving atom.

The statement needs no primitivity, no tie and no nonvanishing reading.  The
strict form under primitivity is the landed `mirror_reading_sq_lt_of_primitive`.

At a `K4` circuit incidence the base triple has six such exchanges, one for each
fan, so the null direction of the base gap is read at least as strongly by every
circuit atom as by either base atom it can replace.  These six floors are the
input the sign law of the complement determinant needs.
-/

namespace Gtz

open Matrix Finset

variable {m : ℕ}

/-- Exchanging one member of a subset changes its atom sum by one atom matrix in
and one out. -/
theorem subsetSum_exchange (D : WeightedDesign m 3) {C : Finset (Fin m)}
    {leaving entering : Fin m} (hleaving : leaving ∈ C) (hentering : entering ∉ C) :
    subsetSum D (insert entering (C.erase leaving))
      = subsetSum D C - atomMatrix (D.atom leaving) + atomMatrix (D.atom entering) := by
  have hnotMem : entering ∉ C.erase leaving := fun hmem =>
    hentering (Finset.mem_of_mem_erase hmem)
  rw [subsetSum, Finset.sum_insert hnotMem, subsetSum,
    ← Finset.add_sum_erase _ _ hleaving]
  abel

/-- **THE EXCHANGE FLOOR AT A NULL DIRECTION.**  If a weak dominator has a null
direction and one exchange keeps it a weak dominator, the entering atom reads
that direction at least as strongly as the leaving atom. -/
theorem sq_reading_le_of_null_exchange (D : WeightedDesign m 3)
    {C : Finset (Fin m)} {probe : Fin 3 → ℝ}
    (hnull : probe ⬝ᵥ ((subsetSum D C - 1) *ᵥ probe) = 0)
    {leaving entering : Fin m} (hleaving : leaving ∈ C) (hentering : entering ∉ C)
    (hexchange : Dominates D (insert entering (C.erase leaving))) :
    (D.atom leaving ⬝ᵥ probe) ^ 2 ≤ (D.atom entering ⬝ᵥ probe) ^ 2 := by
  have hform := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hexchange).2 probe
  rw [star_trivial, subsetSum_exchange D hleaving hentering] at hform
  have hsplit : probe ⬝ᵥ ((subsetSum D C - atomMatrix (D.atom leaving)
        + atomMatrix (D.atom entering) - 1) *ᵥ probe)
      = probe ⬝ᵥ ((subsetSum D C - 1) *ᵥ probe)
        - (D.atom leaving ⬝ᵥ probe) ^ 2 + (D.atom entering ⬝ᵥ probe) ^ 2 := by
    have hshape : subsetSum D C - atomMatrix (D.atom leaving)
        + atomMatrix (D.atom entering) - 1
        = (subsetSum D C - 1) - atomMatrix (D.atom leaving)
          + atomMatrix (D.atom entering) := by abel
    rw [hshape, Matrix.add_mulVec, Matrix.sub_mulVec, dotProduct_add,
      dotProduct_sub, atom_form_eq_sq, atom_form_eq_sq]
  rw [hsplit, hnull] at hform
  linarith

/-! ## The six exchange floors of a `K4` circuit incidence -/

/-- Rewriting one exchange of the base triple as the fan it names. -/
theorem base_exchange_eq {a b c w : Fin m} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (haw : a ≠ w) :
    insert w (({a, b, c} : Finset (Fin m)).erase a) = {b, c, w} := by
  ext label
  simp only [Finset.mem_insert, Finset.mem_erase, Finset.mem_singleton]
  constructor
  · rintro (rfl | ⟨hne, hmem⟩)
    · exact Or.inr (Or.inr rfl)
    · rcases hmem with rfl | rfl | rfl
      · exact absurd rfl hne
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
  · rintro (rfl | rfl | rfl)
    · exact Or.inr ⟨Ne.symm hab, Or.inr (Or.inl rfl)⟩
    · exact Or.inr ⟨Ne.symm hac, Or.inr (Or.inr rfl)⟩
    · exact Or.inl rfl

/-- **THE SIX EXCHANGE FLOORS OF A `K4` CIRCUIT INCIDENCE.**  At the null
direction of the base gap every circuit atom outreads both base atoms it can
replace. -/
theorem kFourIncidence_null_exchange_floors (D : WeightedDesign 6 3)
    {baseA baseB baseC circuitAB circuitAC circuitBC : Fin 6}
    (hAB : baseA ≠ baseB) (hAC : baseA ≠ baseC) (hBC : baseB ≠ baseC)
    (hAx : baseA ≠ circuitAB) (hBx : baseB ≠ circuitAB) (hCx : baseC ≠ circuitAB)
    (hAy : baseA ≠ circuitAC) (hBy : baseB ≠ circuitAC) (hCy : baseC ≠ circuitAC)
    (hAz : baseA ≠ circuitBC) (hBz : baseB ≠ circuitBC) (hCz : baseC ≠ circuitBC)
    {probe : Fin 3 → ℝ}
    (hnull : probe ⬝ᵥ ((subsetSum D {baseA, baseB, baseC} - 1) *ᵥ probe) = 0)
    (hfanBCx : Dominates D {baseB, baseC, circuitAB})
    (hfanACx : Dominates D {baseA, baseC, circuitAB})
    (hfanBCy : Dominates D {baseB, baseC, circuitAC})
    (hfanABy : Dominates D {baseA, baseB, circuitAC})
    (hfanACz : Dominates D {baseA, baseC, circuitBC})
    (hfanABz : Dominates D {baseA, baseB, circuitBC}) :
    ((D.atom baseA ⬝ᵥ probe) ^ 2 ≤ (D.atom circuitAB ⬝ᵥ probe) ^ 2
        ∧ (D.atom baseB ⬝ᵥ probe) ^ 2 ≤ (D.atom circuitAB ⬝ᵥ probe) ^ 2)
      ∧ ((D.atom baseA ⬝ᵥ probe) ^ 2 ≤ (D.atom circuitAC ⬝ᵥ probe) ^ 2
        ∧ (D.atom baseC ⬝ᵥ probe) ^ 2 ≤ (D.atom circuitAC ⬝ᵥ probe) ^ 2)
      ∧ ((D.atom baseB ⬝ᵥ probe) ^ 2 ≤ (D.atom circuitBC ⬝ᵥ probe) ^ 2
        ∧ (D.atom baseC ⬝ᵥ probe) ^ 2 ≤ (D.atom circuitBC ⬝ᵥ probe) ^ 2) := by
  have hmemA : baseA ∈ ({baseA, baseB, baseC} : Finset (Fin 6)) := by simp
  have hmemB : baseB ∈ ({baseA, baseB, baseC} : Finset (Fin 6)) := by simp
  have hmemC : baseC ∈ ({baseA, baseB, baseC} : Finset (Fin 6)) := by simp
  have hxout : circuitAB ∉ ({baseA, baseB, baseC} : Finset (Fin 6)) := by
    simp [Ne.symm hAx, Ne.symm hBx, Ne.symm hCx]
  have hyout : circuitAC ∉ ({baseA, baseB, baseC} : Finset (Fin 6)) := by
    simp [Ne.symm hAy, Ne.symm hBy, Ne.symm hCy]
  have hzout : circuitBC ∉ ({baseA, baseB, baseC} : Finset (Fin 6)) := by
    simp [Ne.symm hAz, Ne.symm hBz, Ne.symm hCz]
  have hsetA : ∀ w : Fin 6, baseA ≠ w →
      insert w (({baseA, baseB, baseC} : Finset (Fin 6)).erase baseA)
        = {baseB, baseC, w} := fun w hw => base_exchange_eq hAB hAC hBC hw
  have hsetB : ∀ w : Fin 6, baseB ≠ w →
      insert w (({baseA, baseB, baseC} : Finset (Fin 6)).erase baseB)
        = {baseA, baseC, w} := by
    intro w hw
    have hperm : ({baseA, baseB, baseC} : Finset (Fin 6)) = {baseB, baseA, baseC} := by
      ext label
      simp only [Finset.mem_insert, Finset.mem_singleton]
      tauto
    rw [hperm]
    exact base_exchange_eq (Ne.symm hAB) hBC hAC hw
  have hsetC : ∀ w : Fin 6, baseC ≠ w →
      insert w (({baseA, baseB, baseC} : Finset (Fin 6)).erase baseC)
        = {baseA, baseB, w} := by
    intro w hw
    have hperm : ({baseA, baseB, baseC} : Finset (Fin 6)) = {baseC, baseA, baseB} := by
      ext label
      simp only [Finset.mem_insert, Finset.mem_singleton]
      tauto
    rw [hperm]
    exact base_exchange_eq (Ne.symm hAC) (Ne.symm hBC) hAB hw
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · exact sq_reading_le_of_null_exchange D hnull hmemA hxout
      (by rw [hsetA circuitAB hAx]; exact hfanBCx)
  · exact sq_reading_le_of_null_exchange D hnull hmemB hxout
      (by rw [hsetB circuitAB hBx]; exact hfanACx)
  · exact sq_reading_le_of_null_exchange D hnull hmemA hyout
      (by rw [hsetA circuitAC hAy]; exact hfanBCy)
  · exact sq_reading_le_of_null_exchange D hnull hmemC hyout
      (by rw [hsetC circuitAC hCy]; exact hfanABy)
  · exact sq_reading_le_of_null_exchange D hnull hmemB hzout
      (by rw [hsetB circuitBC hBz]; exact hfanACz)
  · exact sq_reading_le_of_null_exchange D hnull hmemC hzout
      (by rw [hsetC circuitBC hCz]; exact hfanABz)

end Gtz
