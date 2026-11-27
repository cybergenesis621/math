import GodelAscension.CoreKernel
import GodelAscension.FiniteGroupCodeBridge
import GodelAscension.Cayley_AC_6_4_Group
import GodelAscension.Cayley_AC_6_3_SchemeA_Base
import GodelAscension.Cayley_AC_6_3_SchemeA_C0
import GodelAscension.Cayley_AC_6_3_SchemeA_C1
import GodelAscension.Cayley_AC_6_3_SchemeA
import GodelAscension.Cayley_AC_6_3_SchemeB_H

namespace GodelAscension.Cayley_AC_6_3_SchemeB_T3

open GodelAscension.CoreKernel
open GodelAscension.FiniteGroupCodeBridge
open GodelAscension.Cayley_AC_6_4_Group
open GodelAscension.Cayley_AC_6_3_SchemeA_Base
open GodelAscension.Cayley_AC_6_3_SchemeA_C0
open GodelAscension.Cayley_AC_6_3_SchemeA_C1
open GodelAscension.Cayley_AC_6_3_SchemeA
open GodelAscension.Cayley_AC_6_3_SchemeB_H

set_option maxRecDepth 4000 in set_option maxHeartbeats 15000000 in theorem trans3_k6_s0 : checkTrans3Slice ⟨6, by omega⟩ 0 180 (by omega) = true := by decide
set_option maxRecDepth 4000 in set_option maxHeartbeats 15000000 in theorem trans3_k6_s1 : checkTrans3Slice ⟨6, by omega⟩ 180 180 (by omega) = true := by decide
set_option maxRecDepth 4000 in set_option maxHeartbeats 15000000 in theorem trans3_k6_s2 : checkTrans3Slice ⟨6, by omega⟩ 360 180 (by omega) = true := by decide
set_option maxRecDepth 4000 in set_option maxHeartbeats 15000000 in theorem trans3_k6_s3 : checkTrans3Slice ⟨6, by omega⟩ 540 180 (by omega) = true := by decide
theorem trans3_k6 : checkTrans3K ⟨6, by omega⟩ = true := by unfold checkTrans3K; exact allFinFast_720_of_slices4 trans3_k6_s0 trans3_k6_s1 trans3_k6_s2 trans3_k6_s3
set_option maxRecDepth 4000 in set_option maxHeartbeats 15000000 in theorem trans3_k7_s0 : checkTrans3Slice ⟨7, by omega⟩ 0 180 (by omega) = true := by decide
set_option maxRecDepth 4000 in set_option maxHeartbeats 15000000 in theorem trans3_k7_s1 : checkTrans3Slice ⟨7, by omega⟩ 180 180 (by omega) = true := by decide
set_option maxRecDepth 4000 in set_option maxHeartbeats 15000000 in theorem trans3_k7_s2 : checkTrans3Slice ⟨7, by omega⟩ 360 180 (by omega) = true := by decide
set_option maxRecDepth 4000 in set_option maxHeartbeats 15000000 in theorem trans3_k7_s3 : checkTrans3Slice ⟨7, by omega⟩ 540 180 (by omega) = true := by decide
theorem trans3_k7 : checkTrans3K ⟨7, by omega⟩ = true := by unfold checkTrans3K; exact allFinFast_720_of_slices4 trans3_k7_s0 trans3_k7_s1 trans3_k7_s2 trans3_k7_s3


end GodelAscension.Cayley_AC_6_3_SchemeB_T3
