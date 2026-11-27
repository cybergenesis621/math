import GodelAscension.CoreKernel
import GodelAscension.FiniteGroupCodeBridge
import GodelAscension.Cayley_AC_6_4_Group
import GodelAscension.Cayley_AC_6_3_SchemeA_Base
import GodelAscension.Cayley_AC_6_3_SchemeA_C0
import GodelAscension.Cayley_AC_6_3_SchemeA_C1
import GodelAscension.Cayley_AC_6_3_SchemeA
import GodelAscension.Cayley_AC_6_3_SchemeB_H
import GodelAscension.Cayley_AC_6_3_SchemeB_Core
import GodelAscension.Cayley_AC_6_3_SchemeB_F20
import GodelAscension.Cayley_AC_6_3_SchemeB
import GodelAscension.Cayley_AC_6_3_Cert_Base
import GodelAscension.Cayley_AC_6_3_BlocksF20_Def

namespace GodelAscension.Cayley_AC_6_3_BlocksS4_Def

open GodelAscension.CoreKernel
open GodelAscension.FiniteGroupCodeBridge
open GodelAscension.Cayley_AC_6_4_Group
open GodelAscension.Cayley_AC_6_3_SchemeA_Base
open GodelAscension.Cayley_AC_6_3_SchemeA_C0
open GodelAscension.Cayley_AC_6_3_SchemeA_C1
open GodelAscension.Cayley_AC_6_3_SchemeA
open GodelAscension.Cayley_AC_6_3_SchemeB_H
open GodelAscension.Cayley_AC_6_3_SchemeB_Core
open GodelAscension.Cayley_AC_6_3_SchemeB_F20
open GodelAscension.Cayley_AC_6_3_SchemeB
open GodelAscension.Cayley_AC_6_3_Cert_Base
open GodelAscension.Cayley_AC_6_3_BlocksF20_Def

-- Check upper-triangle invariant on sparseA_1
set_option maxHeartbeats 15000000 in
theorem b1_upper_ok :
    allFinFast 112 (fun r => (sparseA_1 r).all (fun e => Nat.ble e.r e.c)) 112 (Nat.le_refl 112) = true := by decide

-- ============================================================================
-- Block 1: `S4` M_1 (dim 38)
-- ============================================================================

def m1S4RowOrbs (a : Fin 38) : List (Fin 38 × List Nat) :=
  let rep := m1S4Rep a; let kRaw := classOrb3Raw rep; let hP := ofFin6 (conjToClassRep3 rep)
  (List.finRange 38).map fun b =>
    (b, (m1S4List b).map fun yb => if Nat.blt kRaw 8 then redPairOrb3RawNat kRaw (toFin6FastRaw (hP.conj (ofFin6 yb))) else 112)

def checkM1S4RowComp (a : Fin 38) (compCache : List (Fin 38 × List (Nat × Nat))) : Bool :=
  let sza := m1S4Size a
  allFinFast 112 (fun r =>
    let sp := sparseA_1 r
    let LU := compCache.filterMap fun (b, cp) =>
      if Nat.blt b.val a.val then none
      else let c := countPairsNat r.val cp; if Nat.beq c 0 then none else let v := sza * Int.ofNat c; if v == 0 then none else some (SE.mk a.val b.val v)
    let LL := compCache.filterMap fun (b, cp) =>
      if Nat.blt b.val a.val then
        let c := countPairsNat r.val cp; if Nat.beq c 0 then none else let v := sza * Int.ofNat c; if v == 0 then none else some (SE.mk b.val a.val v)
      else none
    listSEEq LU (sp.filter fun e => e.r == a.val) &&
    listSEEq LL (sp.filter fun e => e.c == a.val && !(e.r == a.val))) 112 (Nat.le_refl 112)

def checkM1S4Row (a : Fin 38) : Bool := checkM1S4RowComp a ((m1S4RowOrbs a).map fun (b, os) => (b, compressOrbs os))

end GodelAscension.Cayley_AC_6_3_BlocksS4_Def
