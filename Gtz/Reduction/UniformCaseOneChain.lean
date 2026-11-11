/-
# Case I of the uniform `(6,3)` cell: the chain to the 1997 statement

`Gtz/Reduction/UniformCaseOneCore.lean` proves the core of Case I, `Gtz.caseOneCore`.
`Gtz/Reduction/UniformCaseOneBridge.lean` proves that the core gives Case I at each uniform design,
and that Case I and the open Prop W give `Gtz.GtzOriginal 6 3`.  This module joins the two modules.

## The results

* `Gtz.uniformCaseOne`: Case I holds at each uniform `(6,3)` design.  If a triple has a positive
  determinant, and the triple and its complement do not dominate, some triple dominates.
* `Gtz.gtzOriginal_six_three_of_W`: the open Prop W
  (`Gtz.UniformDominatorOfNonpositiveDeterminants`) gives `Gtz.GtzOriginal 6 3`.
* `Gtz.gtzOriginal_six_three_iff_W`: the 1997 statement at `(6,3)` is equivalent to W.

So the one open statement of the uniform `(6,3)` cell is W: if each of the twenty determinants
`det (P[C] - (1/6) 1)` is nonpositive, some triple dominates.
-/
import Mathlib
import Gtz.Reduction.UniformCaseOneCore
import Gtz.Reduction.UniformCaseOneBridge

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Gtz

/-- **Case I holds at each uniform `(6,3)` design.**  Let a triple have a positive determinant, and
let the triple and its complement not dominate.  Then some triple dominates. -/
theorem uniformCaseOne : UniformCaseOne :=
  uniformCaseOne_of_caseOneCore caseOneCore

/-- **THE 1997 STATEMENT AT `(6,3)` FROM THE ONE PROP W.**  If each uniform design with twenty
nonpositive determinants has a dominating triple, `Gtz.GtzOriginal 6 3` holds.  The Props U and V
of the TOP2 chain are not necessary. -/
theorem gtzOriginal_six_three_of_W (hW : UniformDominatorOfNonpositiveDeterminants) :
    GtzOriginal 6 3 :=
  gtzOriginal_six_three_of_caseOneCore_of_W caseOneCore hW

/-- **THE EQUIVALENCE.**  The 1997 statement at `(6,3)` holds if and only if W holds. -/
theorem gtzOriginal_six_three_iff_W :
    GtzOriginal 6 3 ↔ UniformDominatorOfNonpositiveDeterminants :=
  ⟨uniformDominatorOfNonpositiveDeterminants_of_gtzOriginal, gtzOriginal_six_three_of_W⟩

end Gtz
