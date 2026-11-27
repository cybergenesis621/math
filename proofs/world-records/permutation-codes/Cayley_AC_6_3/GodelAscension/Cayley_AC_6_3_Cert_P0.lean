import GodelAscension.Cayley_AC_6_3_Cert_Base

namespace GodelAscension.Cayley_AC_6_3_Cert_P0

open GodelAscension.CoreKernel
open GodelAscension.Cayley_AC_6_3_Cert_Base

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 60000000 in
theorem cayley_ac_6_3_ub37_check_c0 :
    allFin 16 (fun i =>
      let g : Fin 112 := ⟨0 + i.val, by omega⟩
      decide (fastTrace g ≤ 0 * 1 - certObj g)) = true := by
  decide

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 60000000 in
theorem cayley_ac_6_3_ub37_check_c1 :
    allFin 16 (fun i =>
      let g : Fin 112 := ⟨16 + i.val, by omega⟩
      decide (fastTrace g ≤ 0 * 1 - certObj g)) = true := by
  decide

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 60000000 in
theorem cayley_ac_6_3_ub37_check_c2 :
    allFin 16 (fun i =>
      let g : Fin 112 := ⟨32 + i.val, by omega⟩
      decide (fastTrace g ≤ 0 * 1 - certObj g)) = true := by
  decide

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 60000000 in
theorem cayley_ac_6_3_ub37_check_c3 :
    allFin 16 (fun i =>
      let g : Fin 112 := ⟨48 + i.val, by omega⟩
      decide (fastTrace g ≤ 0 * 1 - certObj g)) = true := by
  decide

end GodelAscension.Cayley_AC_6_3_Cert_P0
