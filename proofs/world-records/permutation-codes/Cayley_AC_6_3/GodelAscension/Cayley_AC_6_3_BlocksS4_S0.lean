import GodelAscension.CoreKernel
import GodelAscension.FiniteGroupCodeBridge
import GodelAscension.Cayley_AC_6_4_Group
import GodelAscension.Cayley_AC_6_3_SchemeA_Base
import GodelAscension.Cayley_AC_6_3_SchemeA_C0
import GodelAscension.Cayley_AC_6_3_SchemeA_C1
import GodelAscension.Cayley_AC_6_3_SchemeA
import GodelAscension.Cayley_AC_6_3_SchemeB_H
import GodelAscension.Cayley_AC_6_3_SchemeB_Core
import GodelAscension.Cayley_AC_6_3_SchemeB_F20
import GodelAscension.Cayley_AC_6_3_SchemeB
import GodelAscension.Cayley_AC_6_3_Cert_Base
import GodelAscension.Cayley_AC_6_3_BlocksF20_Def
import GodelAscension.Cayley_AC_6_3_BlocksS4_Def

namespace GodelAscension.Cayley_AC_6_3_BlocksS4_S0

open GodelAscension.CoreKernel
open GodelAscension.FiniteGroupCodeBridge
open GodelAscension.Cayley_AC_6_4_Group
open GodelAscension.Cayley_AC_6_3_SchemeA_Base
open GodelAscension.Cayley_AC_6_3_SchemeA_C0
open GodelAscension.Cayley_AC_6_3_SchemeA_C1
open GodelAscension.Cayley_AC_6_3_SchemeA
open GodelAscension.Cayley_AC_6_3_SchemeB_H
open GodelAscension.Cayley_AC_6_3_SchemeB_Core
open GodelAscension.Cayley_AC_6_3_SchemeB_F20
open GodelAscension.Cayley_AC_6_3_SchemeB
open GodelAscension.Cayley_AC_6_3_Cert_Base
open GodelAscension.Cayley_AC_6_3_BlocksF20_Def
open GodelAscension.Cayley_AC_6_3_BlocksS4_Def

def b1_clit_0 : List (Fin 38 × List (Nat × Nat)) := [(⟨0, by omega⟩, [(0, 1)]), (⟨1, by omega⟩, [(1, 12)]), (⟨2, by omega⟩, [(1, 12)]), (⟨3, by omega⟩, [(1, 12)]), (⟨4, by omega⟩, [(2, 12)]), (⟨5, by omega⟩, [(2, 12)]), (⟨6, by omega⟩, [(2, 8)]), (⟨7, by omega⟩, [(1, 24)]), (⟨8, by omega⟩, [(3, 24)]), (⟨9, by omega⟩, [(3, 24)]), (⟨10, by omega⟩, [(1, 24)]), (⟨11, by omega⟩, [(2, 24)]), (⟨12, by omega⟩, [(3, 24)]), (⟨13, by omega⟩, [(3, 24)]), (⟨14, by omega⟩, [(2, 24)]), (⟨15, by omega⟩, [(4, 3)]), (⟨16, by omega⟩, [(2, 12)]), (⟨17, by omega⟩, [(5, 12)]), (⟨18, by omega⟩, [(5, 12)]), (⟨19, by omega⟩, [(2, 12)]), (⟨20, by omega⟩, [(4, 12)]), (⟨21, by omega⟩, [(5, 12)]), (⟨22, by omega⟩, [(2, 8)]), (⟨23, by omega⟩, [(6, 8)]), (⟨24, by omega⟩, [(6, 8)]), (⟨25, by omega⟩, [(2, 8)]), (⟨26, by omega⟩, [(1, 6)]), (⟨27, by omega⟩, [(5, 6)]), (⟨28, by omega⟩, [(3, 24)]), (⟨29, by omega⟩, [(7, 24)]), (⟨30, by omega⟩, [(7, 24)]), (⟨31, by omega⟩, [(3, 24)]), (⟨32, by omega⟩, [(5, 24)]), (⟨33, by omega⟩, [(7, 24)]), (⟨34, by omega⟩, [(7, 24)]), (⟨35, by omega⟩, [(5, 24)]), (⟨36, by omega⟩, [(6, 24)]), (⟨37, by omega⟩, [(7, 24)])]
set_option maxHeartbeats 15000000 in theorem b1_comp_0 : ((m1S4RowOrbs ⟨0, by omega⟩).map fun (b, os) => (b, compressOrbs os)) = b1_clit_0 := by decide
set_option maxHeartbeats 15000000 in theorem b1_chk_0 : checkM1S4RowComp ⟨0, by omega⟩ b1_clit_0 = true := by decide
theorem b1_row_0 : checkM1S4Row ⟨0, by omega⟩ = true := by unfold checkM1S4Row; rw [b1_comp_0]; exact b1_chk_0

end GodelAscension.Cayley_AC_6_3_BlocksS4_S0
