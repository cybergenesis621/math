import GodelAscension.CoreKernel
import GodelAscension.FiniteGroupCodeBridge
import GodelAscension.Cayley_AC_6_4_Group
import GodelAscension.Cayley_AC_6_3_SchemeA_Base
import GodelAscension.Cayley_AC_6_3_SchemeB_H5a

namespace GodelAscension.Cayley_AC_6_3_SchemeB_H5b

open GodelAscension.CoreKernel
open GodelAscension.FiniteGroupCodeBridge
open GodelAscension.Cayley_AC_6_4_Group
open GodelAscension.Cayley_AC_6_3_SchemeA_Base
open GodelAscension.Cayley_AC_6_3_SchemeB_H5a

def hist3_k5_mid2 : List Int := [0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 8, 2, 0, 0, 0, 0, 12, 0, 12, 0, 0, 8, 0, 0, 0, 12, 12, 0, 0, 0, 12, 0, 12, 12, 0, 0, 12, 0, 0, 4, 0, 0, 0, 0, 12, 12, 0, 0, 0, 0, 8, 0, 4, 0, 0, 0, 4, 0, 0, 0, 8, 0, 0, 0, 0, 8, 12, 8, 0, 0, 12, 12, 0, 12, 20, 12, 0, 0, 4, 0, 0, 0, 0, 0, 4, 8, 0, 0, 0, 0, 16, 0, 0, 0, 0, 4, 4, 4, 8, 8, 4, 4, 4, 0, 0, 0, 0, 0, 0]
set_option maxRecDepth 4000 in set_option maxHeartbeats 15000000 in theorem hist3_k5_c1 : (((List.finRange 720).drop 240).take 240).foldl (fun acc y => incBucket (redPairOrb3Raw ⟨5, by omega⟩ y) acc) hist3_k5_mid1 = hist3_k5_mid2 := by decide

end GodelAscension.Cayley_AC_6_3_SchemeB_H5b
