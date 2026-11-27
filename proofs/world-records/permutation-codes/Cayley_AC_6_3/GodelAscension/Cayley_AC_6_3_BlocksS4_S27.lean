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

namespace GodelAscension.Cayley_AC_6_3_BlocksS4_S27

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

def b1_clit_27 : List (Fin 38 × List (Nat × Nat)) := [(⟨0, by omega⟩, [(5, 1)]), (⟨1, by omega⟩, [(21, 4), (29, 4), (19, 4)]), (⟨2, by omega⟩, [(21, 4), (29, 4), (19, 4)]), (⟨3, by omega⟩, [(24, 8), (42, 4)]), (⟨4, by omega⟩, [(48, 4), (33, 4), (36, 4)]), (⟨5, by omega⟩, [(48, 4), (33, 4), (36, 4)]), (⟨6, by omega⟩, [(13, 4)]), (⟨7, by omega⟩, [(36, 4), (33, 4), (21, 4), (39, 4), (28, 4), (35, 4)]), (⟨8, by omega⟩, [(74, 4), (73, 4), (78, 4)]), (⟨9, by omega⟩, [(74, 4), (73, 4), (78, 4)]), (⟨10, by omega⟩, [(36, 4), (33, 4), (21, 4), (39, 4), (28, 4), (35, 4)]), (⟨11, by omega⟩, [(70, 4), (53, 4), (68, 4), (55, 4), (63, 4), (59, 4)]), (⟨12, by omega⟩, [(88, 4), (93, 8), (77, 4), (87, 4), (81, 4)]), (⟨13, by omega⟩, [(81, 4), (77, 4), (87, 4), (88, 4), (93, 8)]), (⟨14, by omega⟩, [(59, 4), (68, 4), (55, 4), (70, 4), (63, 4), (53, 4)]), (⟨15, by omega⟩, [(14, 1)]), (⟨16, by omega⟩, [(69, 4), (29, 4), (48, 4)]), (⟨17, by omega⟩, [(77, 4)]), (⟨18, by omega⟩, [(77, 4)]), (⟨19, by omega⟩, [(69, 4), (29, 4), (48, 4)]), (⟨20, by omega⟩, [(68, 8), (98, 4)]), (⟨21, by omega⟩, [(77, 8), (104, 4)]), (⟨22, by omega⟩, [(47, 4), (19, 4)]), (⟨23, by omega⟩, [(76, 4)]), (⟨24, by omega⟩, [(76, 4)]), (⟨25, by omega⟩, [(47, 4), (19, 4)]), (⟨26, by omega⟩, [(13, 4), (14, 1)]), (⟨27, by omega⟩, [(5, 1)]), (⟨28, by omega⟩, [(74, 4), (76, 4), (78, 4), (73, 4), (77, 4)]), (⟨29, by omega⟩, [(39, 4), (47, 4), (35, 4), (28, 4), (69, 4)]), (⟨30, by omega⟩, [(39, 4), (47, 4), (35, 4), (28, 4), (69, 4)]), (⟨31, by omega⟩, [(74, 4), (76, 4), (78, 4), (73, 4), (77, 4)]), (⟨32, by omega⟩, [(93, 8), (101, 4), (99, 4), (103, 4)]), (⟨33, by omega⟩, [(53, 4), (102, 4), (100, 4), (105, 4), (63, 4), (24, 4)]), (⟨34, by omega⟩, [(24, 4), (105, 4), (63, 4), (53, 4), (100, 4), (102, 4)]), (⟨35, by omega⟩, [(103, 4), (93, 8), (99, 4), (101, 4)]), (⟨36, by omega⟩, [(88, 8), (101, 8), (104, 4)]), (⟨37, by omega⟩, [(70, 8), (102, 8), (42, 4), (98, 4)])]
set_option maxHeartbeats 15000000 in theorem b1_comp_27 : ((m1S4RowOrbs ⟨27, by omega⟩).map fun (b, os) => (b, compressOrbs os)) = b1_clit_27 := by decide
set_option maxHeartbeats 15000000 in theorem b1_chk_27 : checkM1S4RowComp ⟨27, by omega⟩ b1_clit_27 = true := by decide
theorem b1_row_27 : checkM1S4Row ⟨27, by omega⟩ = true := by unfold checkM1S4Row; rw [b1_comp_27]; exact b1_chk_27

end GodelAscension.Cayley_AC_6_3_BlocksS4_S27
