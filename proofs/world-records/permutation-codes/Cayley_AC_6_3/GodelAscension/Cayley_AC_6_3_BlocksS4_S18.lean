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

namespace GodelAscension.Cayley_AC_6_3_BlocksS4_S18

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

def b1_clit_18 : List (Fin 38 × List (Nat × Nat)) := [(⟨0, by omega⟩, [(5, 1)]), (⟨1, by omega⟩, [(35, 4), (39, 2), (19, 2), (28, 2), (14, 1), (13, 1)]), (⟨2, by omega⟩, [(33, 2), (21, 6), (36, 2), (13, 1)]), (⟨3, by omega⟩, [(24, 2), (28, 2), (39, 2), (33, 2), (36, 2), (13, 2)]), (⟨4, by omega⟩, [(53, 2), (63, 2), (48, 2), (47, 4), (13, 2)]), (⟨5, by omega⟩, [(55, 2), (59, 2), (29, 2), (19, 4)]), (⟨6, by omega⟩, [(48, 2), (33, 2), (29, 2), (36, 2)]), (⟨7, by omega⟩, [(42, 2), (24, 2), (21, 4), (28, 2), (29, 4), (35, 2), (36, 2), (39, 2), (33, 2), (19, 2)]), (⟨8, by omega⟩, [(93, 4), (74, 4), (77, 6), (78, 4), (76, 2), (73, 4)]), (⟨9, by omega⟩, [(87, 2), (81, 2), (73, 2), (74, 2), (78, 2)]), (⟨10, by omega⟩, [(24, 2), (42, 2), (36, 2), (35, 2), (19, 2), (29, 4), (39, 2), (33, 2), (21, 4), (28, 2)]), (⟨11, by omega⟩, [(68, 2), (55, 2), (70, 2), (53, 2), (47, 2), (19, 2), (69, 4), (29, 2), (48, 4), (36, 2)]), (⟨12, by omega⟩, [(93, 4), (88, 4), (77, 2), (78, 6), (73, 2), (74, 2)]), (⟨13, by omega⟩, [(77, 4), (87, 2), (76, 6), (74, 4), (73, 4), (81, 2)]), (⟨14, by omega⟩, [(63, 2), (70, 2), (48, 4), (69, 4), (33, 2), (59, 2), (68, 2), (47, 2), (19, 2), (29, 2)]), (⟨15, by omega⟩, [(68, 2)]), (⟨16, by omega⟩, [(59, 2), (70, 2), (33, 2), (63, 2), (68, 2), (13, 1)]), (⟨17, by omega⟩, [(103, 2), (101, 4), (99, 2)]), (⟨18, by omega⟩, [(93, 4), (5, 1)]), (⟨19, by omega⟩, [(68, 2), (53, 2), (36, 2), (70, 2), (55, 2), (13, 1)]), (⟨20, by omega⟩, [(68, 6), (98, 4), (14, 1)]), (⟨21, by omega⟩, [(77, 2), (99, 2), (103, 2), (93, 4)]), (⟨22, by omega⟩, [(53, 2), (55, 2), (36, 2), (48, 2)]), (⟨23, by omega⟩, [(104, 2), (88, 2), (76, 4)]), (⟨24, by omega⟩, [(88, 2)]), (⟨25, by omega⟩, [(63, 2), (59, 2), (48, 2), (33, 2)]), (⟨26, by omega⟩, [(24, 2), (19, 2), (21, 2)]), (⟨27, by omega⟩, [(77, 2)]), (⟨28, by omega⟩, [(81, 2), (93, 4), (87, 2), (88, 2), (73, 2), (77, 2), (78, 2), (74, 2)]), (⟨29, by omega⟩, [(105, 2), (98, 2), (70, 2), (102, 4), (39, 2), (69, 6), (100, 2), (47, 2), (28, 2)]), (⟨30, by omega⟩, [(24, 4), (70, 2), (42, 2), (53, 2), (28, 2), (63, 2), (39, 2), (35, 2)]), (⟨31, by omega⟩, [(77, 2), (93, 4), (81, 2), (78, 2), (88, 2), (87, 2), (74, 2), (73, 2)]), (⟨32, by omega⟩, [(99, 2), (101, 2), (93, 4), (103, 2), (104, 2), (77, 6)]), (⟨33, by omega⟩, [(63, 4), (102, 6), (98, 2), (53, 4), (28, 2), (35, 4), (39, 2)]), (⟨34, by omega⟩, [(24, 4), (100, 4), (105, 4), (47, 4), (39, 2), (42, 2), (102, 2), (28, 2)]), (⟨35, by omega⟩, [(93, 4), (101, 2), (77, 6), (104, 2), (103, 2), (99, 2)]), (⟨36, by omega⟩, [(88, 4), (101, 8), (104, 2), (76, 4)]), (⟨37, by omega⟩, [(102, 4), (70, 4), (63, 2), (105, 2), (69, 2), (35, 2), (53, 2), (100, 2), (47, 2)])]
set_option maxHeartbeats 15000000 in theorem b1_comp_18 : ((m1S4RowOrbs ⟨18, by omega⟩).map fun (b, os) => (b, compressOrbs os)) = b1_clit_18 := by decide
set_option maxHeartbeats 15000000 in theorem b1_chk_18 : checkM1S4RowComp ⟨18, by omega⟩ b1_clit_18 = true := by decide
theorem b1_row_18 : checkM1S4Row ⟨18, by omega⟩ = true := by unfold checkM1S4Row; rw [b1_comp_18]; exact b1_chk_18

end GodelAscension.Cayley_AC_6_3_BlocksS4_S18
