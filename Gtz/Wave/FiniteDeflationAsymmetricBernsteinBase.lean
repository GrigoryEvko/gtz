/-
# Lightweight finite constructors for the asymmetric Bernstein tensor
-/
import Gtz.Wave.FiniteDeflationSymmetricCoefficient

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Gtz

def finiteCollarFinEleven {α : Type} (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 : α) : Fin 11 -> α :=
  Fin.cases a0 (Fin.cases a1 (Fin.cases a2 (Fin.cases a3 (Fin.cases a4 (Fin.cases a5 (Fin.cases a6 (Fin.cases a7 (Fin.cases a8 (Fin.cases a9 (fun _ => a10))))))))))

def finiteCollarFinTwentyOne {α : Type} (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 : α) : Fin 21 -> α :=
  Fin.cases a0 (Fin.cases a1 (Fin.cases a2 (Fin.cases a3 (Fin.cases a4 (Fin.cases a5 (Fin.cases a6 (Fin.cases a7 (Fin.cases a8 (Fin.cases a9 (Fin.cases a10 (Fin.cases a11 (Fin.cases a12 (Fin.cases a13 (Fin.cases a14 (Fin.cases a15 (Fin.cases a16 (Fin.cases a17 (Fin.cases a18 (Fin.cases a19 (fun _ => a20))))))))))))))))))))

end Gtz

