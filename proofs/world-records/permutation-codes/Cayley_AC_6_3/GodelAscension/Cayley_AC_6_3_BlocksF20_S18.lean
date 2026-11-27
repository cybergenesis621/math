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

namespace GodelAscension.Cayley_AC_6_3_BlocksF20_S18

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

def b0_clit_36 : List (Fin 37 × List (Nat × Nat)) := [(⟨0, by omega⟩, [(5, 1)]), (⟨1, by omega⟩, [(36, 4), (39, 4), (42, 4), (19, 4), (21, 4)]), (⟨2, by omega⟩, [(33, 4), (21, 4), (24, 4), (35, 4), (29, 4)]), (⟨3, by omega⟩, [(24, 4), (29, 4), (21, 4), (28, 4), (19, 4)]), (⟨4, by omega⟩, [(29, 4), (33, 4), (70, 4), (53, 4), (48, 4)]), (⟨5, by omega⟩, [(48, 8), (68, 4), (55, 4), (33, 4)]), (⟨6, by omega⟩, [(55, 4), (47, 4), (68, 4), (63, 4)]), (⟨7, by omega⟩, [(13, 4), (36, 4), (39, 4), (35, 4), (21, 4)]), (⟨8, by omega⟩, [(87, 4), (74, 8), (93, 4)]), (⟨9, by omega⟩, [(76, 4), (93, 8)]), (⟨10, by omega⟩, [(33, 4), (14, 1)]), (⟨11, by omega⟩, [(77, 8), (87, 4)]), (⟨12, by omega⟩, [(77, 4), (88, 4), (73, 4), (78, 4)]), (⟨13, by omega⟩, [(19, 4), (53, 4), (70, 4), (59, 4), (13, 4)]), (⟨14, by omega⟩, [(28, 4)]), (⟨15, by omega⟩, [(93, 4), (88, 4), (73, 8)]), (⟨16, by omega⟩, [(78, 8), (81, 8), (74, 4)]), (⟨17, by omega⟩, [(69, 4), (59, 4), (36, 8), (63, 4)]), (⟨18, by omega⟩, [(98, 4), (68, 4)]), (⟨19, by omega⟩, [(69, 4), (19, 4), (47, 4), (29, 4), (48, 4)]), (⟨20, by omega⟩, [(93, 4), (104, 4), (103, 4)]), (⟨21, by omega⟩, [(93, 4), (77, 8), (101, 4)]), (⟨22, by omega⟩, [(77, 8), (99, 4)]), (⟨23, by omega⟩, [(68, 4), (14, 1)]), (⟨24, by omega⟩, [(88, 8), (101, 4), (76, 4)]), (⟨25, by omega⟩, [(101, 4), (76, 4), (104, 4)]), (⟨26, by omega⟩, [(93, 4), (103, 4), (101, 4)]), (⟨27, by omega⟩, [(74, 4)]), (⟨28, by omega⟩, [(63, 4), (39, 8), (105, 4), (70, 4)]), (⟨29, by omega⟩, [(78, 4), (76, 4), (73, 4), (77, 4)]), (⟨30, by omega⟩, [(35, 4), (24, 4), (70, 4), (102, 4), (47, 4)]), (⟨31, by omega⟩, [(42, 4), (53, 4), (105, 4), (69, 4), (35, 4)]), (⟨32, by omega⟩, [(47, 4), (63, 4), (100, 4), (98, 4)]), (⟨33, by omega⟩, [(93, 4)]), (⟨34, by omega⟩, [(102, 4), (24, 4), (53, 4), (28, 4), (69, 4)]), (⟨35, by omega⟩, [(102, 8), (100, 4), (28, 4)]), (⟨36, by omega⟩, [(99, 4), (5, 1)])]
set_option maxHeartbeats 15000000 in theorem b0_comp_36 : ((m1F20RowOrbs ⟨36, by omega⟩).map fun (b, os) => (b, compressOrbs os)) = b0_clit_36 := by decide
set_option maxHeartbeats 15000000 in theorem b0_chk_36 : checkM1F20RowComp ⟨36, by omega⟩ b0_clit_36 = true := by decide
theorem b0_row_36 : checkM1F20Row ⟨36, by omega⟩ = true := by unfold checkM1F20Row; rw [b0_comp_36]; exact b0_chk_36

end GodelAscension.Cayley_AC_6_3_BlocksF20_S18
