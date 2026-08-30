/-
# Same-class member replacement in the primal projection

Two atoms in one rank-two tie class differ by a square-one scalar.  The
co-weighted total-gap hat therefore changes by that scalar and by the explicit
co-root attached to the replaced label.  Squaring removes the scalar:

```
  (1-t_p) H_{l,m}^2 = (1-t_m) H_{l,p}^2.
```

Through the sharp involution `P_D = 1-H_E`, the identical law holds for every
off-diagonal entry of the primal projection.  This is the member-level input
needed to extend the three representative formulas to the full `1+2+2`
label set.
-/
import Gtz.Wave.FiveThreeSharpProjectionClassReadings
import Gtz.Wave.SelectionClassMemberSigns

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 3200000

namespace Gtz

open Matrix

/-- A member of a rank-two tie class changes a total-gap hat column by a
square-one sign and the two co-roots, in division-free form. -/
theorem exists_coRoot_mul_totalGapHat_member_eq
    {size : ℕ} (design : WeightedDesign size 2) (htie : IsTie design)
    (left pivot member : Fin size) (hmember : member ∈ tieClass design pivot) :
    ∃ sign : ℝ, sign^2 = 1
      ∧ coRoot design pivot * totalGapHat design left member
        = sign * coRoot design member * totalGapHat design left pivot := by
  obtain ⟨sign, hsignSq, hsign⟩ :=
    exists_sq_eq_one_smul_of_mem_tieClass design htie hmember
  refine ⟨sign, hsignSq, ?_⟩
  rw [totalGapHat_apply, totalGapHat_apply, hsign, Matrix.mulVec_smul,
    dotProduct_smul, smul_eq_mul]
  ring

/-- **THE TOTAL-GAP HAT MEMBER-REPLACEMENT SQUARE LAW.** -/
theorem coWeight_mul_totalGapHat_member_sq
    {size : ℕ} (design : WeightedDesign size 2) (htie : IsTie design)
    (hm : 2 ≤ size) (left pivot member : Fin size)
    (hmember : member ∈ tieClass design pivot) :
    (1-design.weight pivot) * totalGapHat design left member ^ 2
      = (1-design.weight member) * totalGapHat design left pivot ^ 2 := by
  obtain ⟨sign, hsignSq, htransport⟩ :=
    exists_coRoot_mul_totalGapHat_member_eq
      design htie left pivot member hmember
  have hsquare := congrArg (fun value : ℝ => value^2) htransport
  simp only [mul_pow, coRoot_sq design hm, hsignSq, one_mul] at hsquare
  exact hsquare

/-- **THE PRIMAL PROJECTION MEMBER-REPLACEMENT SQUARE LAW.**

The left label is required to be outside the replaced pair so both entries of
`1-H` are off diagonal. -/
theorem coWeight_mul_projectionOfDesign_member_sq_of_sharp
    {size rank : ℕ} (design : WeightedDesign size rank)
    (dual : NaimarkDual design 2) (frame : SharpFrame dual)
    (hm : 2 ≤ size)
    (htieSharp : IsTie (naimarkSharpDesign frame hm))
    (left pivot member : Fin size) (hleftPivot : left ≠ pivot)
    (hleftMember : left ≠ member)
    (hmember : member ∈ tieClass (naimarkSharpDesign frame hm) pivot) :
    (1-design.weight pivot) * projectionOfDesign design left member ^ 2
      = (1-design.weight member) * projectionOfDesign design left pivot ^ 2 := by
  let sharp := naimarkSharpDesign frame hm
  have hhat := coWeight_mul_totalGapHat_member_sq
    sharp htieSharp hm left pivot member hmember
  have hprojection : projectionOfDesign design = 1 - totalGapHat sharp :=
    projectionOfDesign_eq_one_sub_totalGapHat_naimarkSharpDesign frame hm
  have hleftMemberEntry : projectionOfDesign design left member
      = -(totalGapHat sharp left member) := by
    rw [hprojection, Matrix.sub_apply, Matrix.one_apply_ne hleftMember, zero_sub]
  have hleftPivotEntry : projectionOfDesign design left pivot
      = -(totalGapHat sharp left pivot) := by
    rw [hprojection, Matrix.sub_apply, Matrix.one_apply_ne hleftPivot, zero_sub]
  have hsharpWeight : sharp.weight = design.weight := rfl
  rw [hsharpWeight] at hhat
  rw [hleftMemberEntry, hleftPivotEntry]
  simpa only [neg_sq] using hhat

/-- Cancel a positive reference co-weight to transport any cleared square
formula across a member-replacement relation. -/
theorem scaled_sq_eq_of_coWeight_member_relation
    {reference member scale referenceValue memberValue rhs : ℝ}
    (hreference : 0 < reference)
    (hmember : reference * memberValue^2 = member * referenceValue^2)
    (hbase : (scale * referenceValue)^2 = reference * rhs) :
    (scale * memberValue)^2 = member * rhs := by
  apply mul_left_cancel₀ hreference.ne'
  calc
    reference * (scale * memberValue)^2
        = scale^2 * (reference * memberValue^2) := by ring
    _ = scale^2 * (member * referenceValue^2) := by rw [hmember]
    _ = member * (scale * referenceValue)^2 := by ring
    _ = member * (reference * rhs) := by rw [hbase]
    _ = reference * (member * rhs) := by ring

/-- The five canonical member-replacement laws for the two doubleton sharp
classes.  Together with the three representative squares they determine all
cross-class off-diagonal squares of the primal projection. -/
theorem canonical_projection_memberReplacement_squares_of_sharp
    (design : WeightedDesign 5 3) (dual : NaimarkDual design 2)
    (frame : SharpFrame dual)
    (htieSharp : IsTie (naimarkSharpDesign frame (by norm_num)))
    (relabel : Equiv.Perm (Fin 5))
    (hbeta : tieClass (naimarkSharpDesign frame (by norm_num)) (relabel 1)
      = {relabel 1, relabel 2})
    (hgamma : tieClass (naimarkSharpDesign frame (by norm_num)) (relabel 3)
      = {relabel 3, relabel 4}) :
    (1-design.weight (relabel 1))
          * projectionOfDesign design (relabel 0) (relabel 2)^2
        = (1-design.weight (relabel 2))
          * projectionOfDesign design (relabel 0) (relabel 1)^2
      ∧ (1-design.weight (relabel 3))
          * projectionOfDesign design (relabel 0) (relabel 4)^2
        = (1-design.weight (relabel 4))
          * projectionOfDesign design (relabel 0) (relabel 3)^2
      ∧ (1-design.weight (relabel 1))
          * projectionOfDesign design (relabel 3) (relabel 2)^2
        = (1-design.weight (relabel 2))
          * projectionOfDesign design (relabel 3) (relabel 1)^2
      ∧ (1-design.weight (relabel 3))
          * projectionOfDesign design (relabel 1) (relabel 4)^2
        = (1-design.weight (relabel 4))
          * projectionOfDesign design (relabel 1) (relabel 3)^2
      ∧ (1-design.weight (relabel 3))
          * projectionOfDesign design (relabel 2) (relabel 4)^2
        = (1-design.weight (relabel 4))
          * projectionOfDesign design (relabel 2) (relabel 3)^2 := by
  have hbetaMem : relabel 2 ∈
      tieClass (naimarkSharpDesign frame (by norm_num)) (relabel 1) := by
    rw [hbeta]
    simp
  have hgammaMem : relabel 4 ∈
      tieClass (naimarkSharpDesign frame (by norm_num)) (relabel 3) := by
    rw [hgamma]
    simp
  have h01 : relabel 0 ≠ relabel 1 := relabel.injective.ne (by decide)
  have h02 : relabel 0 ≠ relabel 2 := relabel.injective.ne (by decide)
  have h03 : relabel 0 ≠ relabel 3 := relabel.injective.ne (by decide)
  have h04 : relabel 0 ≠ relabel 4 := relabel.injective.ne (by decide)
  have h31 : relabel 3 ≠ relabel 1 := relabel.injective.ne (by decide)
  have h32 : relabel 3 ≠ relabel 2 := relabel.injective.ne (by decide)
  have h13 : relabel 1 ≠ relabel 3 := relabel.injective.ne (by decide)
  have h14 : relabel 1 ≠ relabel 4 := relabel.injective.ne (by decide)
  have h23 : relabel 2 ≠ relabel 3 := relabel.injective.ne (by decide)
  have h24 : relabel 2 ≠ relabel 4 := relabel.injective.ne (by decide)
  exact ⟨
    coWeight_mul_projectionOfDesign_member_sq_of_sharp
      design dual frame (by norm_num) htieSharp
      (relabel 0) (relabel 1) (relabel 2) h01 h02 hbetaMem,
    coWeight_mul_projectionOfDesign_member_sq_of_sharp
      design dual frame (by norm_num) htieSharp
      (relabel 0) (relabel 3) (relabel 4) h03 h04 hgammaMem,
    coWeight_mul_projectionOfDesign_member_sq_of_sharp
      design dual frame (by norm_num) htieSharp
      (relabel 3) (relabel 1) (relabel 2) h31 h32 hbetaMem,
    coWeight_mul_projectionOfDesign_member_sq_of_sharp
      design dual frame (by norm_num) htieSharp
      (relabel 1) (relabel 3) (relabel 4) h13 h14 hgammaMem,
    coWeight_mul_projectionOfDesign_member_sq_of_sharp
      design dual frame (by norm_num) htieSharp
      (relabel 2) (relabel 3) (relabel 4) h23 h24 hgammaMem⟩

/-- **ALL EIGHT CROSS-CLASS PRIMAL PROJECTION SQUARES.**

The representative formulas and the five member-replacement laws close the
entire `1+2+2` cross-class square table. -/
theorem exists_projectionOfDesign_allClassCross_sq_of_sharp
    (design : WeightedDesign 5 3) (htie : IsTie design)
    (dual : NaimarkDual design 2) (frame : SharpFrame dual)
    (relabel : Equiv.Perm (Fin 5))
    (halpha : tieClass (naimarkSharpDesign frame (by norm_num)) (relabel 0)
      = {relabel 0})
    (hbeta : tieClass (naimarkSharpDesign frame (by norm_num)) (relabel 1)
      = {relabel 1, relabel 2})
    (hgamma : tieClass (naimarkSharpDesign frame (by norm_num)) (relabel 3)
      = {relabel 3, relabel 4}) :
    ∃ a b g : ℝ,
      0 < a ∧ 0 < b ∧ 0 < g
        ∧ a^2+b^2+g^2+1 = 4*a^2*b^2*g^2
        ∧ (let scale := a^2*(16*b^2*g^2-1)
           let betaTerm := (a*b*(4*g^2+1))^2
           let gammaTerm := (a*g*(4*b^2+1))^2
           let crossTerm := (2*a^2*b*g)^2
           (scale * projectionOfDesign design (relabel 0) (relabel 1))^2
                = (1-design.weight (relabel 0))
                    * (1-design.weight (relabel 1)) * betaTerm
             ∧ (scale * projectionOfDesign design (relabel 0) (relabel 2))^2
                = (1-design.weight (relabel 0))
                    * (1-design.weight (relabel 2)) * betaTerm
             ∧ (scale * projectionOfDesign design (relabel 0) (relabel 3))^2
                = (1-design.weight (relabel 0))
                    * (1-design.weight (relabel 3)) * gammaTerm
             ∧ (scale * projectionOfDesign design (relabel 0) (relabel 4))^2
                = (1-design.weight (relabel 0))
                    * (1-design.weight (relabel 4)) * gammaTerm
             ∧ (scale * projectionOfDesign design (relabel 1) (relabel 3))^2
                = (1-design.weight (relabel 1))
                    * (1-design.weight (relabel 3)) * crossTerm
             ∧ (scale * projectionOfDesign design (relabel 1) (relabel 4))^2
                = (1-design.weight (relabel 1))
                    * (1-design.weight (relabel 4)) * crossTerm
             ∧ (scale * projectionOfDesign design (relabel 2) (relabel 3))^2
                = (1-design.weight (relabel 2))
                    * (1-design.weight (relabel 3)) * crossTerm
             ∧ (scale * projectionOfDesign design (relabel 2) (relabel 4))^2
                = (1-design.weight (relabel 2))
                    * (1-design.weight (relabel 4)) * crossTerm) := by
  let sharp := naimarkSharpDesign frame (by norm_num : (2 : ℕ) ≤ 5)
  have htieSharp : IsTie sharp :=
    isTie_naimarkSharpDesign_of_isTie frame (by norm_num) htie
  obtain ⟨a, b, g, ha, hb, hg, hchart, hab01, hag03, hbg13⟩ :=
    exists_projectionOfDesign_classRepresentative_offdiag_sq_of_sharp
      design htie dual frame relabel halpha hbeta hgamma
  obtain ⟨hbeta02, hgamma04, hbeta32, hgamma14, hgamma24⟩ :=
    canonical_projection_memberReplacement_squares_of_sharp
      design dual frame htieSharp relabel hbeta hgamma
  have hsymm : ∀ first second,
      projectionOfDesign design first second = projectionOfDesign design second first := by
    intro first second
    have hentry := congrFun (congrFun (projectionOfDesign_transpose design) first) second
    simpa only [Matrix.transpose_apply] using hentry.symm
  have hbeta23 : (1-design.weight (relabel 1))
        * projectionOfDesign design (relabel 2) (relabel 3)^2
      = (1-design.weight (relabel 2))
        * projectionOfDesign design (relabel 1) (relabel 3)^2 := by
    rw [hsymm (relabel 2) (relabel 3), hsymm (relabel 1) (relabel 3)]
    exact hbeta32
  have hc0 : 0 < 1-design.weight (relabel 0) := by
    linarith [weight_lt_one design (by norm_num) (relabel 0)]
  have hc1 : 0 < 1-design.weight (relabel 1) := by
    linarith [weight_lt_one design (by norm_num) (relabel 1)]
  have hc3 : 0 < 1-design.weight (relabel 3) := by
    linarith [weight_lt_one design (by norm_num) (relabel 3)]
  have hab01ForBeta :
      (a^2*(16*b^2*g^2-1)
          * projectionOfDesign design (relabel 0) (relabel 1))^2
        = (1-design.weight (relabel 1))
          * ((1-design.weight (relabel 0))*(a*b*(4*g^2+1))^2) := by
    calc
      _ = (1-design.weight (relabel 0))*(1-design.weight (relabel 1))
          * (a*b*(4*g^2+1))^2 := hab01
      _ = _ := by ring
  have hab02Raw := scaled_sq_eq_of_coWeight_member_relation
    hc1 hbeta02 hab01ForBeta
  have hab02 :
      (a^2*(16*b^2*g^2-1)
          * projectionOfDesign design (relabel 0) (relabel 2))^2
        = (1-design.weight (relabel 0))*(1-design.weight (relabel 2))
          * (a*b*(4*g^2+1))^2 := by
    calc
      _ = (1-design.weight (relabel 2))
          * ((1-design.weight (relabel 0))*(a*b*(4*g^2+1))^2) := hab02Raw
      _ = _ := by ring
  have hag03ForGamma :
      (a^2*(16*b^2*g^2-1)
          * projectionOfDesign design (relabel 0) (relabel 3))^2
        = (1-design.weight (relabel 3))
          * ((1-design.weight (relabel 0))*(a*g*(4*b^2+1))^2) := by
    calc
      _ = (1-design.weight (relabel 0))*(1-design.weight (relabel 3))
          * (a*g*(4*b^2+1))^2 := hag03
      _ = _ := by ring
  have hag04Raw := scaled_sq_eq_of_coWeight_member_relation
    hc3 hgamma04 hag03ForGamma
  have hag04 :
      (a^2*(16*b^2*g^2-1)
          * projectionOfDesign design (relabel 0) (relabel 4))^2
        = (1-design.weight (relabel 0))*(1-design.weight (relabel 4))
          * (a*g*(4*b^2+1))^2 := by
    calc
      _ = (1-design.weight (relabel 4))
          * ((1-design.weight (relabel 0))*(a*g*(4*b^2+1))^2) := hag04Raw
      _ = _ := by ring
  have hbg13ForGamma :
      (a^2*(16*b^2*g^2-1)
          * projectionOfDesign design (relabel 1) (relabel 3))^2
        = (1-design.weight (relabel 3))
          * ((1-design.weight (relabel 1))*(2*a^2*b*g)^2) := by
    calc
      _ = (1-design.weight (relabel 1))*(1-design.weight (relabel 3))
          * (2*a^2*b*g)^2 := hbg13
      _ = _ := by ring
  have hbg14Raw := scaled_sq_eq_of_coWeight_member_relation
    hc3 hgamma14 hbg13ForGamma
  have hbg14 :
      (a^2*(16*b^2*g^2-1)
          * projectionOfDesign design (relabel 1) (relabel 4))^2
        = (1-design.weight (relabel 1))*(1-design.weight (relabel 4))
          * (2*a^2*b*g)^2 := by
    calc
      _ = (1-design.weight (relabel 4))
          * ((1-design.weight (relabel 1))*(2*a^2*b*g)^2) := hbg14Raw
      _ = _ := by ring
  have hbg13ForBeta :
      (a^2*(16*b^2*g^2-1)
          * projectionOfDesign design (relabel 1) (relabel 3))^2
        = (1-design.weight (relabel 1))
          * ((1-design.weight (relabel 3))*(2*a^2*b*g)^2) := by
    calc
      _ = (1-design.weight (relabel 1))*(1-design.weight (relabel 3))
          * (2*a^2*b*g)^2 := hbg13
      _ = _ := by ring
  have hbg23Raw := scaled_sq_eq_of_coWeight_member_relation
    hc1 hbeta23 hbg13ForBeta
  have hbg23 :
      (a^2*(16*b^2*g^2-1)
          * projectionOfDesign design (relabel 2) (relabel 3))^2
        = (1-design.weight (relabel 2))*(1-design.weight (relabel 3))
          * (2*a^2*b*g)^2 := by
    calc
      _ = (1-design.weight (relabel 2))
          * ((1-design.weight (relabel 3))*(2*a^2*b*g)^2) := hbg23Raw
      _ = _ := by ring
  have hbg23ForGamma :
      (a^2*(16*b^2*g^2-1)
          * projectionOfDesign design (relabel 2) (relabel 3))^2
        = (1-design.weight (relabel 3))
          * ((1-design.weight (relabel 2))*(2*a^2*b*g)^2) := by
    calc
      _ = (1-design.weight (relabel 2))*(1-design.weight (relabel 3))
          * (2*a^2*b*g)^2 := hbg23
      _ = _ := by ring
  have hbg24Raw := scaled_sq_eq_of_coWeight_member_relation
    hc3 hgamma24 hbg23ForGamma
  have hbg24 :
      (a^2*(16*b^2*g^2-1)
          * projectionOfDesign design (relabel 2) (relabel 4))^2
        = (1-design.weight (relabel 2))*(1-design.weight (relabel 4))
          * (2*a^2*b*g)^2 := by
    calc
      _ = (1-design.weight (relabel 4))
          * ((1-design.weight (relabel 2))*(2*a^2*b*g)^2) := hbg24Raw
      _ = _ := by ring
  refine ⟨a, b, g, ha, hb, hg, hchart, ?_⟩
  exact ⟨hab01, hab02, hag03, hag04, hbg13, hbg14, hbg23, hbg24⟩

end Gtz
