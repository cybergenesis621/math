import GodelAscension.CoreKernel
import GodelAscension.FiniteGroupCodeBridge
import GodelAscension.Cayley_AC_6_4_Group
import GodelAscension.Cayley_AC_6_3_SchemeA_Base
import GodelAscension.Cayley_AC_6_3_SchemeB_H6a

namespace GodelAscension.Cayley_AC_6_3_SchemeB_H6b

open GodelAscension.CoreKernel
open GodelAscension.FiniteGroupCodeBridge
open GodelAscension.Cayley_AC_6_4_Group
open GodelAscension.Cayley_AC_6_3_SchemeA_Base
open GodelAscension.Cayley_AC_6_3_SchemeB_H6a

def hist3_k6_mid2 : List Int := [0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 14, 28, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 28, 0, 20, 0, 0, 0, 14, 0, 0, 7, 0, 0, 6, 0, 0, 0, 0, 0, 0, 20, 0, 0, 20, 0, 0, 0, 0, 0, 0, 0, 20, 0, 0, 0, 14, 0, 0, 0, 0, 0, 0, 0, 0, 0, 28, 0, 0, 14, 0, 0, 0, 0, 10, 0, 20, 0, 20, 0, 0, 10, 0, 0, 0, 0, 2, 1, 0, 0, 0, 6, 0, 0, 5, 0, 1, 7, 5, 10, 1, 2]
set_option maxRecDepth 4000 in set_option maxHeartbeats 15000000 in theorem hist3_k6_c1 : (((List.finRange 720).drop 240).take 240).foldl (fun acc y => incBucket (redPairOrb3Raw ⟨6, by omega⟩ y) acc) hist3_k6_mid1 = hist3_k6_mid2 := by decide

end GodelAscension.Cayley_AC_6_3_SchemeB_H6b
