import GodelAscension.CoreKernel
import GodelAscension.FiniteGroupCodeBridge
import GodelAscension.Cayley_AC_6_4_Group
import GodelAscension.Cayley_AC_6_3_SchemeA_Base

namespace GodelAscension.Cayley_AC_6_3_SchemeB_H7a

open GodelAscension.CoreKernel
open GodelAscension.FiniteGroupCodeBridge
open GodelAscension.Cayley_AC_6_4_Group
open GodelAscension.Cayley_AC_6_3_SchemeA_Base

def hist3_k7_mid1 : List Int := [0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 0, 0, 0, 6, 6, 4, 6, 0, 0, 4, 0, 6, 6, 0, 0, 4, 4, 0, 0, 0, 4, 6, 0, 2, 0, 0, 0, 0, 2, 0, 4, 0, 0, 4, 2, 2, 0, 4, 4, 0, 0, 4, 4, 2, 2, 0, 4, 0, 4, 0, 2, 2, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 4, 0, 4, 0, 0, 0, 4, 0, 0, 2, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
set_option maxRecDepth 4000 in set_option maxHeartbeats 15000000 in theorem hist3_k7_c0 : ((List.finRange 720).take 240).foldl (fun acc y => incBucket (redPairOrb3Raw ⟨7, by omega⟩ y) acc) zeroHist112 = hist3_k7_mid1 := by decide

end GodelAscension.Cayley_AC_6_3_SchemeB_H7a
