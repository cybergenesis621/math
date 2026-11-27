import GodelAscension.CoreKernel
import GodelAscension.FiniteGroupCodeBridge
import GodelAscension.Cayley_AC_6_4_Group
import GodelAscension.Cayley_AC_6_3_SchemeA_Base
import GodelAscension.Cayley_AC_6_3_SchemeA_C0
import GodelAscension.Cayley_AC_6_3_SchemeA_C1
import GodelAscension.Cayley_AC_6_3_SchemeA

namespace GodelAscension.Cayley_AC_6_3_SchemeB_H4

open GodelAscension.CoreKernel
open GodelAscension.FiniteGroupCodeBridge
open GodelAscension.Cayley_AC_6_4_Group
open GodelAscension.Cayley_AC_6_3_SchemeA_Base
open GodelAscension.Cayley_AC_6_3_SchemeA_C0
open GodelAscension.Cayley_AC_6_3_SchemeA_C1
open GodelAscension.Cayley_AC_6_3_SchemeA

set_option maxRecDepth 4000 in set_option maxHeartbeats 15000000 in theorem hist3_k4 : histFin720_112 (redPairOrb3Raw ⟨4, by omega⟩) = redFiber3List ⟨4, by omega⟩ := by decide

end GodelAscension.Cayley_AC_6_3_SchemeB_H4
