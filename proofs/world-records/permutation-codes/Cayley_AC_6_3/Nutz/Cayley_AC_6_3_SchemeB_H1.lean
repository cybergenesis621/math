import Nutz.CoreKernel
import Nutz.FiniteGroupCodeBridge
import Nutz.Cayley_AC_6_4_Group
import Nutz.Cayley_AC_6_3_SchemeA_Base
import Nutz.Cayley_AC_6_3_SchemeA_C0
import Nutz.Cayley_AC_6_3_SchemeA_C1
import Nutz.Cayley_AC_6_3_SchemeA

namespace Nutz.Cayley_AC_6_3_SchemeB_H1

open Nutz.CoreKernel
open Nutz.FiniteGroupCodeBridge
open Nutz.Cayley_AC_6_4_Group
open Nutz.Cayley_AC_6_3_SchemeA_Base
open Nutz.Cayley_AC_6_3_SchemeA_C0
open Nutz.Cayley_AC_6_3_SchemeA_C1
open Nutz.Cayley_AC_6_3_SchemeA

set_option maxRecDepth 4000 in set_option maxHeartbeats 15000000 in theorem hist3_k1 : histFin720_112 (redPairOrb3Raw ⟨1, by omega⟩) = redFiber3List ⟨1, by omega⟩ := by decide

end Nutz.Cayley_AC_6_3_SchemeB_H1
