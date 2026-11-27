import Nutz.CoreKernel
import Nutz.FiniteGroupCodeBridge
import Nutz.Cayley_AC_6_4_Group
import Nutz.Cayley_AC_6_3_SchemeA_Base
import Nutz.Cayley_AC_6_3_SchemeA_C0
import Nutz.Cayley_AC_6_3_SchemeA_C1
import Nutz.Cayley_AC_6_3_SchemeA
import Nutz.Cayley_AC_6_3_SchemeB_H

namespace Nutz.Cayley_AC_6_3_SchemeB_T3

open Nutz.CoreKernel
open Nutz.FiniteGroupCodeBridge
open Nutz.Cayley_AC_6_4_Group
open Nutz.Cayley_AC_6_3_SchemeA_Base
open Nutz.Cayley_AC_6_3_SchemeA_C0
open Nutz.Cayley_AC_6_3_SchemeA_C1
open Nutz.Cayley_AC_6_3_SchemeA
open Nutz.Cayley_AC_6_3_SchemeB_H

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


end Nutz.Cayley_AC_6_3_SchemeB_T3
