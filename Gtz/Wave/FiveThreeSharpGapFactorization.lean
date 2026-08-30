/-
# Factor the primal chart gap through sharp co-readings

If `E` is the sharp design of `D`, the landed involution gives

```
  P_D = 1 - totalGapHat E.
```

Entrywise, `totalGapHat E` is the co-root product times the total-gap inverse
pairing.  Subtracting the original weight diagonal therefore factors the full
primal chart gap as

```
  M_D(i,j) = coRoot_E(i) coRoot_E(j)
    * (delta(i,j) - coPairing_E(i,j)).
```

Consequently division by the co-roots conjugates kernel vectors of the sharp
co-reading gap into kernel vectors of the primal chart gap.  This is the exact
normalization used by the symbolic dead-row elimination.
-/
import Gtz.Wave.FiveThreeSharpMemberProjection

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 3200000

namespace Gtz

open Matrix

/-- The Gram defect of the atoms in the inverse total-gap metric. -/
noncomputable def coPairingGap {size rank : ℕ}
    (design : WeightedDesign size rank) : Matrix (Fin size) (Fin size) ℝ :=
  1 - Matrix.of fun first second => coPairing design first second

/-- Divide a label vector by the positive co-root at each label. -/
noncomputable def coRootDescale {size rank : ℕ}
    (design : WeightedDesign size rank) (vector : Fin size → ℝ) : Fin size → ℝ :=
  fun label => vector label / coRoot design label

/-- **THE PRIMAL GAP FACTORS THROUGH THE SHARP CO-READING GAP.** -/
theorem chartStationaryGap_eq_coRoot_mul_coPairingGap
    {size rank corank : ℕ} (design : WeightedDesign size rank)
    (dual : NaimarkDual design corank) (frame : SharpFrame dual)
    (hm : 2 ≤ size) (first second : Fin size) :
    chartStationaryGap (projectionOfDesign design) design.weight first second
      = coRoot (naimarkSharpDesign frame hm) first
        * coRoot (naimarkSharpDesign frame hm) second
        * coPairingGap (naimarkSharpDesign frame hm) first second := by
  let sharp := naimarkSharpDesign frame hm
  have hprojection : projectionOfDesign design = 1 - totalGapHat sharp :=
    projectionOfDesign_eq_one_sub_totalGapHat_naimarkSharpDesign frame hm
  have hweight : sharp.weight = design.weight := rfl
  rw [chartStationaryGap, hprojection, Matrix.sub_apply, Matrix.sub_apply,
    totalGapHat_apply]
  change (1 : Matrix (Fin size) (Fin size) ℝ) first second
        - coRoot sharp first * coRoot sharp second * coPairing sharp first second
        - Matrix.diagonal design.weight first second
      = coRoot sharp first * coRoot sharp second
        * ((1 : Matrix (Fin size) (Fin size) ℝ) first second
          - coPairing sharp first second)
  rcases eq_or_ne first second with rfl | hne
  · rw [Matrix.one_apply_eq, Matrix.diagonal_apply_eq]
    have hroot := coRoot_mul_self sharp hm first
    rw [hweight] at hroot
    have hrootMul : coRoot sharp first * coRoot sharp first
        = 1 - design.weight first := by
      simpa only [pow_two] using hroot
    rw [hrootMul]
    ring
  · rw [Matrix.one_apply_ne hne, Matrix.diagonal_apply_ne _ hne]
    ring

/-- **CO-ROOT DESCALING CONJUGATES THE TWO GAP OPERATORS.** -/
theorem chartStationaryGap_mulVec_coRootDescale
    {size rank corank : ℕ} (design : WeightedDesign size rank)
    (dual : NaimarkDual design corank) (frame : SharpFrame dual)
    (hm : 2 ≤ size) (vector : Fin size → ℝ) :
    chartStationaryGap (projectionOfDesign design) design.weight
        *ᵥ coRootDescale (naimarkSharpDesign frame hm) vector
      = fun label => coRoot (naimarkSharpDesign frame hm) label
          * (coPairingGap (naimarkSharpDesign frame hm) *ᵥ vector) label := by
  let sharp := naimarkSharpDesign frame hm
  funext first
  rw [Matrix.mulVec, Matrix.mulVec, dotProduct, dotProduct, Finset.mul_sum]
  refine Finset.sum_congr rfl fun second _ => ?_
  rw [chartStationaryGap_eq_coRoot_mul_coPairingGap
    design dual frame hm first second]
  dsimp only [coRootDescale]
  have hrootNe : coRoot sharp second ≠ 0 :=
    ne_of_gt (coRoot_pos sharp hm second)
  change coRoot sharp first * coRoot sharp second
        * coPairingGap sharp first second * (vector second / coRoot sharp second)
      = coRoot sharp first * (coPairingGap sharp first second * vector second)
  field_simp

/-- A kernel vector of the sharp co-reading gap therefore gives a kernel
vector of the full primal chart gap after co-root descaling. -/
theorem chartStationaryGap_mulVec_coRootDescale_eq_zero
    {size rank corank : ℕ} (design : WeightedDesign size rank)
    (dual : NaimarkDual design corank) (frame : SharpFrame dual)
    (hm : 2 ≤ size) {vector : Fin size → ℝ}
    (hkernel : coPairingGap (naimarkSharpDesign frame hm) *ᵥ vector = 0) :
    chartStationaryGap (projectionOfDesign design) design.weight
        *ᵥ coRootDescale (naimarkSharpDesign frame hm) vector = 0 := by
  rw [chartStationaryGap_mulVec_coRootDescale design dual frame hm vector,
    hkernel]
  funext label
  simp

/-- A supported unit vector that is locally killed by the sharp co-reading gap
is a zero-value tight direction of the corresponding primal chart block.  No
condition is imposed on the off-support leakage. -/
theorem isChartTightDirection_coRootDescale_of_localKernel
    {size rank corank : ℕ} (design : WeightedDesign size rank)
    (dual : NaimarkDual design corank) (frame : SharpFrame dual)
    (hm : 2 ≤ size) (selected : Finset (Fin size))
    (vector : Fin size → ℝ)
    (hsupport : ∀ label, label ∉ selected → vector label = 0)
    (hlocalKernel : ∀ label ∈ selected,
      (coPairingGap (naimarkSharpDesign frame hm) *ᵥ vector) label = 0)
    (hunit : coRootDescale (naimarkSharpDesign frame hm) vector
        ⬝ᵥ coRootDescale (naimarkSharpDesign frame hm) vector = 1) :
    IsChartTightDirection (projectionOfDesign design) design.weight 0 selected
      (coRootDescale (naimarkSharpDesign frame hm) vector) := by
  refine ⟨hunit, ?_, ?_⟩
  · intro label houtside
    rw [coRootDescale, hsupport label houtside, zero_div]
  · intro label hlabel
    have happly := congrFun
      (chartStationaryGap_mulVec_coRootDescale design dual frame hm vector) label
    rw [hlocalKernel label hlabel, mul_zero] at happly
    simpa using happly

end Gtz
