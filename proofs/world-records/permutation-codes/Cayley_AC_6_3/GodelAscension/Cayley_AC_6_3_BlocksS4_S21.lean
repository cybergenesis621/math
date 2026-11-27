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

namespace GodelAscension.Cayley_AC_6_3_BlocksS4_S21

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

def b1_clit_21 : List (Fin 38 × List (Nat × Nat)) := [(⟨0, by omega⟩, [(5, 1)]), (⟨1, by omega⟩, [(28, 2), (36, 2), (29, 2), (39, 2), (33, 2), (13, 2)]), (⟨2, by omega⟩, [(36, 2), (28, 2), (29, 2), (33, 2), (39, 2), (13, 2)]), (⟨3, by omega⟩, [(42, 2), (21, 4), (35, 4), (14, 1)]), (⟨4, by omega⟩, [(70, 2), (68, 2), (69, 2), (19, 2), (47, 2), (13, 1)]), (⟨5, by omega⟩, [(68, 2), (70, 2), (69, 2), (47, 2), (19, 2), (13, 1)]), (⟨6, by omega⟩, [(69, 4), (48, 4)]), (⟨7, by omega⟩, [(24, 4), (39, 2), (33, 2), (21, 6), (19, 4), (36, 2), (35, 2), (28, 2)]), (⟨8, by omega⟩, [(88, 2), (77, 2), (78, 4), (76, 4), (73, 4), (74, 4)]), (⟨9, by omega⟩, [(77, 2), (88, 2), (76, 4), (78, 4), (73, 4), (74, 4)]), (⟨10, by omega⟩, [(24, 4), (33, 2), (39, 2), (19, 4), (21, 6), (28, 2), (35, 2), (36, 2)]), (⟨11, by omega⟩, [(59, 2), (53, 2), (63, 2), (55, 2), (19, 2), (47, 2), (29, 4), (48, 4), (36, 2), (33, 2)]), (⟨12, by omega⟩, [(93, 4), (81, 2), (87, 2), (74, 2), (73, 2), (77, 4), (78, 2)]), (⟨13, by omega⟩, [(81, 2), (93, 4), (77, 4), (78, 2), (87, 2), (73, 2), (74, 2)]), (⟨14, by omega⟩, [(53, 2), (59, 2), (48, 4), (29, 4), (33, 2), (36, 2), (55, 2), (63, 2), (47, 2), (19, 2)]), (⟨15, by omega⟩, [(98, 2), (14, 1)]), (⟨16, by omega⟩, [(63, 2), (55, 2), (48, 2), (59, 2), (53, 2), (13, 1)]), (⟨17, by omega⟩, [(93, 4), (99, 2), (77, 2), (103, 2)]), (⟨18, by omega⟩, [(99, 2), (93, 4), (77, 2), (103, 2)]), (⟨19, by omega⟩, [(55, 2), (63, 2), (48, 2), (53, 2), (59, 2), (13, 1)]), (⟨20, by omega⟩, [(98, 2), (68, 8)]), (⟨21, by omega⟩, [(104, 2), (101, 4), (5, 1)]), (⟨22, by omega⟩, [(68, 2), (70, 2), (36, 2), (33, 2)]), (⟨23, by omega⟩, [(101, 4), (76, 2)]), (⟨24, by omega⟩, [(101, 4), (76, 2)]), (⟨25, by omega⟩, [(70, 2), (68, 2), (33, 2), (36, 2)]), (⟨26, by omega⟩, [(42, 2), (29, 4)]), (⟨27, by omega⟩, [(104, 2), (77, 4)]), (⟨28, by omega⟩, [(93, 4), (77, 2), (88, 2), (87, 2), (74, 2), (81, 2), (78, 2), (73, 2)]), (⟨29, by omega⟩, [(63, 2), (102, 4), (100, 2), (35, 4), (47, 4), (53, 2), (105, 2), (39, 2), (28, 2)]), (⟨30, by omega⟩, [(100, 2), (102, 4), (63, 2), (47, 4), (35, 4), (105, 2), (53, 2), (28, 2), (39, 2)]), (⟨31, by omega⟩, [(87, 2), (88, 2), (77, 2), (93, 4), (74, 2), (81, 2), (73, 2), (78, 2)]), (⟨32, by omega⟩, [(103, 2), (93, 4), (101, 2), (99, 2), (77, 4)]), (⟨33, by omega⟩, [(53, 2), (105, 2), (63, 2), (70, 4), (100, 2), (102, 2), (24, 2), (69, 4)]), (⟨34, by omega⟩, [(105, 2), (53, 2), (24, 2), (102, 2), (69, 4), (100, 2), (70, 4), (63, 2)]), (⟨35, by omega⟩, [(93, 4), (103, 2), (77, 4), (99, 2), (101, 2)]), (⟨36, by omega⟩, [(104, 4), (88, 8), (76, 4)]), (⟨37, by omega⟩, [(42, 4), (98, 4), (102, 4), (24, 4), (39, 4), (28, 4)])]
set_option maxHeartbeats 15000000 in theorem b1_comp_21 : ((m1S4RowOrbs ⟨21, by omega⟩).map fun (b, os) => (b, compressOrbs os)) = b1_clit_21 := by decide
set_option maxHeartbeats 15000000 in theorem b1_chk_21 : checkM1S4RowComp ⟨21, by omega⟩ b1_clit_21 = true := by decide
theorem b1_row_21 : checkM1S4Row ⟨21, by omega⟩ = true := by unfold checkM1S4Row; rw [b1_comp_21]; exact b1_chk_21

end GodelAscension.Cayley_AC_6_3_BlocksS4_S21
