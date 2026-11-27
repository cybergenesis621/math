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

namespace GodelAscension.Cayley_AC_6_3_BlocksS4_S35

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

def b1_clit_35 : List (Fin 38 × List (Nat × Nat)) := [(⟨0, by omega⟩, [(5, 1)]), (⟨1, by omega⟩, [(24, 2), (39, 1), (28, 1), (21, 2), (33, 1), (42, 1), (35, 1), (29, 1), (36, 1), (19, 1)]), (⟨2, by omega⟩, [(19, 1), (28, 1), (35, 1), (24, 2), (36, 1), (33, 1), (29, 1), (39, 1), (42, 1), (21, 2)]), (⟨3, by omega⟩, [(39, 1), (35, 1), (19, 2), (36, 1), (21, 3), (28, 1), (29, 2), (33, 1)]), (⟨4, by omega⟩, [(59, 1), (29, 1), (55, 1), (70, 1), (63, 1), (69, 1), (48, 2), (33, 1), (68, 1), (53, 1), (36, 1)]), (⟨5, by omega⟩, [(63, 1), (48, 2), (53, 1), (68, 1), (59, 1), (69, 1), (29, 1), (33, 1), (70, 1), (55, 1), (36, 1)]), (⟨6, by omega⟩, [(70, 1), (53, 1), (68, 1), (47, 1), (55, 1), (19, 1), (63, 1), (59, 1)]), (⟨7, by omega⟩, [(24, 4), (33, 1), (42, 2), (29, 4), (19, 4), (35, 1), (28, 1), (39, 1), (21, 5), (36, 1)]), (⟨8, by omega⟩, [(88, 2), (78, 2), (93, 4), (77, 3), (81, 2), (87, 2), (74, 2), (73, 2), (76, 1)]), (⟨9, by omega⟩, [(93, 4), (73, 2), (78, 2), (77, 3), (81, 2), (88, 2), (76, 1), (74, 2), (87, 2)]), (⟨10, by omega⟩, [(39, 3), (13, 4), (35, 3), (28, 3), (14, 1), (36, 3), (21, 3), (33, 3)]), (⟨11, by omega⟩, [(36, 4), (48, 6), (29, 2), (33, 4), (69, 2), (70, 1), (53, 1), (68, 1), (55, 1), (63, 1), (59, 1)]), (⟨12, by omega⟩, [(93, 2), (77, 2), (74, 3), (78, 3), (76, 1), (81, 1), (73, 3), (88, 1), (87, 1)]), (⟨13, by omega⟩, [(74, 3), (76, 1), (78, 3), (73, 3), (77, 2), (81, 1), (87, 1), (88, 1), (93, 2)]), (⟨14, by omega⟩, [(63, 2), (47, 3), (53, 2), (13, 3), (68, 2), (70, 2), (19, 3), (59, 2), (55, 2)]), (⟨15, by omega⟩, [(68, 2), (98, 1)]), (⟨16, by omega⟩, [(68, 1), (33, 2), (63, 1), (53, 1), (55, 1), (48, 2), (70, 1), (59, 1), (36, 2)]), (⟨17, by omega⟩, [(103, 1), (77, 3), (99, 1), (101, 1), (93, 2), (104, 1)]), (⟨18, by omega⟩, [(99, 1), (101, 1), (103, 1), (77, 3), (93, 2), (104, 1)]), (⟨19, by omega⟩, [(47, 3), (48, 2), (19, 3), (29, 2), (69, 2)]), (⟨20, by omega⟩, [(68, 6), (98, 3), (14, 1)]), (⟨21, by omega⟩, [(103, 1), (101, 1), (93, 2), (99, 1), (77, 2)]), (⟨22, by omega⟩, [(53, 1), (55, 1), (68, 1), (63, 1), (70, 1), (13, 1), (59, 1)]), (⟨23, by omega⟩, [(88, 2), (101, 2), (104, 1), (76, 1)]), (⟨24, by omega⟩, [(104, 1), (88, 2), (101, 2), (76, 1)]), (⟨25, by omega⟩, [(48, 2), (29, 2), (69, 2), (47, 1), (19, 1)]), (⟨26, by omega⟩, [(33, 1), (35, 1), (28, 1), (39, 1), (36, 1), (21, 1)]), (⟨27, by omega⟩, [(93, 2), (101, 1), (99, 1), (103, 1)]), (⟨28, by omega⟩, [(93, 4), (77, 2), (87, 2), (78, 2), (88, 2), (73, 2), (74, 2), (81, 2)]), (⟨29, by omega⟩, [(102, 4), (63, 2), (53, 2), (98, 1), (70, 2), (105, 2), (42, 1), (35, 1), (100, 2), (69, 1), (28, 1), (47, 1), (24, 2), (39, 1)]), (⟨30, by omega⟩, [(98, 1), (100, 2), (70, 2), (28, 1), (102, 4), (69, 1), (105, 2), (24, 2), (53, 2), (47, 1), (63, 2), (39, 1), (35, 1), (42, 1)]), (⟨31, by omega⟩, [(77, 4), (76, 4), (74, 4), (73, 4), (78, 4)]), (⟨32, by omega⟩, [(77, 8), (104, 2), (93, 2), (101, 1), (99, 1), (103, 1)]), (⟨33, by omega⟩, [(102, 3), (98, 1), (105, 1), (69, 2), (70, 2), (39, 2), (100, 1), (53, 1), (35, 2), (63, 1), (47, 2), (24, 1), (28, 2), (42, 1)]), (⟨34, by omega⟩, [(105, 1), (47, 2), (102, 3), (28, 2), (69, 2), (63, 1), (39, 2), (24, 1), (70, 2), (42, 1), (100, 1), (53, 1), (98, 1), (35, 2)]), (⟨35, by omega⟩, [(101, 3), (99, 3), (103, 3), (93, 6), (5, 1)]), (⟨36, by omega⟩, [(104, 2), (76, 6), (88, 4), (101, 4)]), (⟨37, by omega⟩, [(69, 2), (100, 2), (47, 2), (39, 2), (102, 2), (105, 2), (24, 2), (28, 2), (63, 2), (35, 2), (53, 2)])]
set_option maxHeartbeats 15000000 in theorem b1_comp_35 : ((m1S4RowOrbs ⟨35, by omega⟩).map fun (b, os) => (b, compressOrbs os)) = b1_clit_35 := by decide
set_option maxHeartbeats 15000000 in theorem b1_chk_35 : checkM1S4RowComp ⟨35, by omega⟩ b1_clit_35 = true := by decide
theorem b1_row_35 : checkM1S4Row ⟨35, by omega⟩ = true := by unfold checkM1S4Row; rw [b1_comp_35]; exact b1_chk_35

end GodelAscension.Cayley_AC_6_3_BlocksS4_S35
