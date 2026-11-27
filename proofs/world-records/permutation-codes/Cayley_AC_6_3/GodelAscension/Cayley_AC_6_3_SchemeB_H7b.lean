import GodelAscension.CoreKernel
import GodelAscension.FiniteGroupCodeBridge
import GodelAscension.Cayley_AC_6_4_Group
import GodelAscension.Cayley_AC_6_3_SchemeA_Base
import GodelAscension.Cayley_AC_6_3_SchemeB_H7a

namespace GodelAscension.Cayley_AC_6_3_SchemeB_H7b

open GodelAscension.CoreKernel
open GodelAscension.FiniteGroupCodeBridge
open GodelAscension.Cayley_AC_6_4_Group
open GodelAscension.Cayley_AC_6_3_SchemeA_Base
open GodelAscension.Cayley_AC_6_3_SchemeB_H7a

def hist3_k7_mid2 : List Int := [0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 8, 0, 0, 0, 9, 9, 8, 9, 0, 0, 8, 0, 9, 9, 0, 0, 8, 8, 0, 0, 0, 8, 9, 0, 4, 0, 0, 0, 0, 7, 0, 8, 0, 0, 8, 7, 7, 0, 8, 8, 0, 0, 8, 8, 7, 7, 0, 8, 0, 8, 0, 7, 7, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 14, 0, 14, 0, 0, 0, 14, 0, 0, 7, 0, 0, 7, 1, 0, 3, 0, 6, 0, 12, 0, 0, 6, 0, 3, 0, 6, 1, 2]
set_option maxRecDepth 4000 in set_option maxHeartbeats 15000000 in theorem hist3_k7_c1 : (((List.finRange 720).drop 240).take 240).foldl (fun acc y => incBucket (redPairOrb3Raw ⟨7, by omega⟩ y) acc) hist3_k7_mid1 = hist3_k7_mid2 := by decide

end GodelAscension.Cayley_AC_6_3_SchemeB_H7b
