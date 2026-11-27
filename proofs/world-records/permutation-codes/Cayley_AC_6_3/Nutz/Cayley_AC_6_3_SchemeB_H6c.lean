import Nutz.CoreKernel
import Nutz.FiniteGroupCodeBridge
import Nutz.Cayley_AC_6_4_Group
import Nutz.Cayley_AC_6_3_SchemeA_Base
import Nutz.Cayley_AC_6_3_SchemeB_H6b

namespace Nutz.Cayley_AC_6_3_SchemeB_H6c

open Nutz.CoreKernel
open Nutz.FiniteGroupCodeBridge
open Nutz.Cayley_AC_6_4_Group
open Nutz.Cayley_AC_6_3_SchemeA_Base
open Nutz.Cayley_AC_6_3_SchemeB_H6b

set_option maxRecDepth 4000 in set_option maxHeartbeats 15000000 in theorem hist3_k6_c2 : (((List.finRange 720).drop 240).drop 240).foldl (fun acc y => incBucket (redPairOrb3Raw ⟨6, by omega⟩ y) acc) hist3_k6_mid2 = redFiber3List ⟨6, by omega⟩ := by decide

end Nutz.Cayley_AC_6_3_SchemeB_H6c
