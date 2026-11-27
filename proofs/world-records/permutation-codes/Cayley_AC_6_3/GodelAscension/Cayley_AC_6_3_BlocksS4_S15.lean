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

namespace GodelAscension.Cayley_AC_6_3_BlocksS4_S15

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

def b1_clit_15 : List (Fin 38 × List (Nat × Nat)) := [(⟨0, by omega⟩, [(4, 1)]), (⟨1, by omega⟩, [(26, 8)]), (⟨2, by omega⟩, [(26, 8)]), (⟨3, by omega⟩, [(14, 4), (38, 8)]), (⟨4, by omega⟩, [(45, 8)]), (⟨5, by omega⟩, [(45, 8)]), (⟨6, by omega⟩, []), (⟨7, by omega⟩, [(38, 8), (26, 16)]), (⟨8, by omega⟩, [(45, 8), (26, 16)]), (⟨9, by omega⟩, [(45, 8), (26, 16)]), (⟨10, by omega⟩, [(38, 8), (26, 16)]), (⟨11, by omega⟩, [(68, 16), (45, 8)]), (⟨12, by omega⟩, [(75, 16), (45, 8)]), (⟨13, by omega⟩, [(75, 16), (45, 8)]), (⟨14, by omega⟩, [(68, 16), (45, 8)]), (⟨15, by omega⟩, [(4, 1)]), (⟨16, by omega⟩, [(68, 8)]), (⟨17, by omega⟩, [(68, 8)]), (⟨18, by omega⟩, [(68, 8)]), (⟨19, by omega⟩, [(68, 8)]), (⟨20, by omega⟩, [(97, 8)]), (⟨21, by omega⟩, [(14, 4), (98, 8)]), (⟨22, by omega⟩, [(45, 8)]), (⟨23, by omega⟩, [(38, 8)]), (⟨24, by omega⟩, [(38, 8)]), (⟨25, by omega⟩, [(45, 8)]), (⟨26, by omega⟩, [(14, 2)]), (⟨27, by omega⟩, [(14, 2)]), (⟨28, by omega⟩, [(75, 8), (45, 8), (26, 8)]), (⟨29, by omega⟩, [(75, 8)]), (⟨30, by omega⟩, [(75, 8)]), (⟨31, by omega⟩, [(75, 8), (45, 8), (26, 8)]), (⟨32, by omega⟩, [(68, 16), (98, 8)]), (⟨33, by omega⟩, [(75, 16), (98, 8)]), (⟨34, by omega⟩, [(75, 16), (98, 8)]), (⟨35, by omega⟩, [(68, 16), (98, 8)]), (⟨36, by omega⟩, [(96, 8), (97, 8), (38, 8)]), (⟨37, by omega⟩, [(96, 8), (98, 8)])]
set_option maxHeartbeats 15000000 in theorem b1_comp_15 : ((m1S4RowOrbs ⟨15, by omega⟩).map fun (b, os) => (b, compressOrbs os)) = b1_clit_15 := by decide
set_option maxHeartbeats 15000000 in theorem b1_chk_15 : checkM1S4RowComp ⟨15, by omega⟩ b1_clit_15 = true := by decide
theorem b1_row_15 : checkM1S4Row ⟨15, by omega⟩ = true := by unfold checkM1S4Row; rw [b1_comp_15]; exact b1_chk_15

end GodelAscension.Cayley_AC_6_3_BlocksS4_S15
