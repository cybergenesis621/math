import GodelAscension.CoreKernel
import GodelAscension.FiniteGroupCodeBridge
import GodelAscension.Cayley_AC_6_4_Group
import GodelAscension.Cayley_AC_6_3_SchemeA_Base
import GodelAscension.Cayley_AC_6_3_SchemeA_C0
import GodelAscension.Cayley_AC_6_3_SchemeA_C1

namespace GodelAscension.Cayley_AC_6_3_SchemeA_R7

open GodelAscension.CoreKernel
open GodelAscension.FiniteGroupCodeBridge
open GodelAscension.Cayley_AC_6_4_Group
open GodelAscension.Cayley_AC_6_3_SchemeA_Base
open GodelAscension.Cayley_AC_6_3_SchemeA_C0
open GodelAscension.Cayley_AC_6_3_SchemeA_C1

set_option maxRecDepth 4000 in set_option maxHeartbeats 15000000 in theorem redProps3_k7_s0 : checkRedProps3Slice ⟨7, by omega⟩ 0 90 (by omega) = true := by decide
set_option maxRecDepth 4000 in set_option maxHeartbeats 15000000 in theorem redProps3_k7_s1 : checkRedProps3Slice ⟨7, by omega⟩ 90 90 (by omega) = true := by decide
set_option maxRecDepth 4000 in set_option maxHeartbeats 15000000 in theorem redProps3_k7_s2 : checkRedProps3Slice ⟨7, by omega⟩ 180 90 (by omega) = true := by decide
set_option maxRecDepth 4000 in set_option maxHeartbeats 15000000 in theorem redProps3_k7_s3 : checkRedProps3Slice ⟨7, by omega⟩ 270 90 (by omega) = true := by decide
set_option maxRecDepth 4000 in set_option maxHeartbeats 15000000 in theorem redProps3_k7_s4 : checkRedProps3Slice ⟨7, by omega⟩ 360 90 (by omega) = true := by decide
set_option maxRecDepth 4000 in set_option maxHeartbeats 15000000 in theorem redProps3_k7_s5 : checkRedProps3Slice ⟨7, by omega⟩ 450 90 (by omega) = true := by decide
set_option maxRecDepth 4000 in set_option maxHeartbeats 15000000 in theorem redProps3_k7_s6 : checkRedProps3Slice ⟨7, by omega⟩ 540 90 (by omega) = true := by decide
set_option maxRecDepth 4000 in set_option maxHeartbeats 15000000 in theorem redProps3_k7_s7 : checkRedProps3Slice ⟨7, by omega⟩ 630 90 (by omega) = true := by decide
theorem redProps3_k7 : checkRedProps3K ⟨7, by omega⟩ = true := by unfold checkRedProps3K; exact allFinFast_720_of_slices8 redProps3_k7_s0 redProps3_k7_s1 redProps3_k7_s2 redProps3_k7_s3 redProps3_k7_s4 redProps3_k7_s5 redProps3_k7_s6 redProps3_k7_s7


end GodelAscension.Cayley_AC_6_3_SchemeA_R7
