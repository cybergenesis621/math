import GodelAscension.CoreKernel
import GodelAscension.FiniteGroupCodeBridge
import GodelAscension.Cayley_AC_6_4_Group
import GodelAscension.Cayley_AC_6_3_SchemeA_Base
import GodelAscension.Cayley_AC_6_3_SchemeB_H7b

namespace GodelAscension.Cayley_AC_6_3_SchemeB_H7c

open GodelAscension.CoreKernel
open GodelAscension.FiniteGroupCodeBridge
open GodelAscension.Cayley_AC_6_4_Group
open GodelAscension.Cayley_AC_6_3_SchemeA_Base
open GodelAscension.Cayley_AC_6_3_SchemeB_H7b

set_option maxRecDepth 4000 in set_option maxHeartbeats 15000000 in theorem hist3_k7_c2 : (((List.finRange 720).drop 240).drop 240).foldl (fun acc y => incBucket (redPairOrb3Raw ⟨7, by omega⟩ y) acc) hist3_k7_mid2 = redFiber3List ⟨7, by omega⟩ := by decide

end GodelAscension.Cayley_AC_6_3_SchemeB_H7c
