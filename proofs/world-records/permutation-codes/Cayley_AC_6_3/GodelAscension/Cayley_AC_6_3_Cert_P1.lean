import GodelAscension.Cayley_AC_6_3_Cert_Base

namespace GodelAscension.Cayley_AC_6_3_Cert_P1

open GodelAscension.CoreKernel
open GodelAscension.Cayley_AC_6_3_Cert_Base

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 60000000 in
theorem cayley_ac_6_3_ub37_check_c4 :
    allFin 16 (fun i =>
      let g : Fin 112 := ⟨64 + i.val, by omega⟩
      decide (fastTrace g ≤ 0 * 1 - certObj g)) = true := by
  decide

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 60000000 in
theorem cayley_ac_6_3_ub37_check_c5 :
    allFin 16 (fun i =>
      let g : Fin 112 := ⟨80 + i.val, by omega⟩
      decide (fastTrace g ≤ 0 * 1 - certObj g)) = true := by
  decide

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 60000000 in
theorem cayley_ac_6_3_ub37_check_c6 :
    allFin 16 (fun i =>
      let g : Fin 112 := ⟨96 + i.val, by omega⟩
      decide (fastTrace g ≤ 0 * 1 - certObj g)) = true := by
  decide

end GodelAscension.Cayley_AC_6_3_Cert_P1
