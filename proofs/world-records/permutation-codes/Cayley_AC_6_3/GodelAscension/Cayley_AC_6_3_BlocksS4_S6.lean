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

namespace GodelAscension.Cayley_AC_6_3_BlocksS4_S6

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

def b1_clit_6 : List (Fin 38 × List (Nat × Nat)) := [(⟨0, by omega⟩, [(2, 1)]), (⟨1, by omega⟩, [(15, 3), (16, 3)]), (⟨2, by omega⟩, [(15, 3), (16, 3)]), (⟨3, by omega⟩, [(19, 6), (11, 6)]), (⟨4, by omega⟩, [(50, 3), (58, 3)]), (⟨5, by omega⟩, [(50, 3), (58, 3)]), (⟨6, by omega⟩, [(2, 1)]), (⟨7, by omega⟩, [(36, 3), (27, 3), (37, 3), (33, 3), (29, 3), (32, 3), (8, 3)]), (⟨8, by omega⟩, [(50, 3), (27, 3), (37, 3), (58, 3), (64, 3), (46, 3), (8, 3)]), (⟨9, by omega⟩, [(50, 3), (27, 3), (37, 3), (58, 3), (64, 3), (46, 3), (8, 3)]), (⟨10, by omega⟩, [(36, 3), (27, 3), (37, 3), (33, 3), (29, 3), (32, 3), (8, 3)]), (⟨11, by omega⟩, [(46, 3), (48, 3), (51, 6), (55, 3), (59, 3), (43, 3)]), (⟨12, by omega⟩, [(46, 3), (45, 3), (56, 3), (52, 3), (60, 3), (61, 3), (43, 3), (11, 3)]), (⟨13, by omega⟩, [(56, 3), (52, 3), (46, 3), (45, 3), (60, 3), (61, 3), (11, 3), (43, 3)]), (⟨14, by omega⟩, [(51, 6), (55, 3), (46, 3), (48, 3), (59, 3), (43, 3)]), (⟨15, by omega⟩, []), (⟨16, by omega⟩, [(50, 3), (66, 3), (64, 3), (58, 3)]), (⟨17, by omega⟩, [(36, 3), (48, 3), (29, 3), (33, 3)]), (⟨18, by omega⟩, [(36, 3), (48, 3), (29, 3), (33, 3)]), (⟨19, by omega⟩, [(50, 3), (66, 3), (64, 3), (58, 3)]), (⟨20, by omega⟩, [(45, 6), (68, 6)]), (⟨21, by omega⟩, [(48, 6), (69, 6)]), (⟨22, by omega⟩, [(44, 1), (48, 3), (46, 3)]), (⟨23, by omega⟩, [(44, 1), (66, 3), (32, 3)]), (⟨24, by omega⟩, [(44, 1), (66, 3), (32, 3)]), (⟨25, by omega⟩, [(44, 1), (48, 3), (46, 3)]), (⟨26, by omega⟩, [(13, 3)]), (⟨27, by omega⟩, [(13, 3)]), (⟨28, by omega⟩, [(49, 3), (15, 3), (57, 3), (50, 3), (16, 3), (58, 3), (65, 3), (67, 3)]), (⟨29, by omega⟩, [(49, 3), (57, 3), (67, 3), (65, 3)]), (⟨30, by omega⟩, [(49, 3), (57, 3), (67, 3), (65, 3)]), (⟨31, by omega⟩, [(49, 3), (15, 3), (57, 3), (50, 3), (16, 3), (58, 3), (65, 3), (67, 3)]), (⟨32, by omega⟩, [(19, 3), (47, 3), (55, 3), (53, 3), (63, 3), (68, 3), (59, 3), (70, 3)]), (⟨33, by omega⟩, [(47, 3), (52, 3), (54, 3), (62, 3), (69, 3), (60, 3), (70, 3)]), (⟨34, by omega⟩, [(52, 3), (54, 3), (47, 3), (60, 3), (62, 3), (69, 3), (70, 3)]), (⟨35, by omega⟩, [(55, 3), (53, 3), (19, 3), (47, 3), (59, 3), (63, 3), (68, 3), (70, 3)]), (⟨36, by omega⟩, [(54, 6), (51, 12), (62, 6)]), (⟨37, by omega⟩, [(53, 6), (56, 6), (63, 6), (61, 6)])]
set_option maxHeartbeats 15000000 in theorem b1_comp_6 : ((m1S4RowOrbs ⟨6, by omega⟩).map fun (b, os) => (b, compressOrbs os)) = b1_clit_6 := by decide
set_option maxHeartbeats 15000000 in theorem b1_chk_6 : checkM1S4RowComp ⟨6, by omega⟩ b1_clit_6 = true := by decide
theorem b1_row_6 : checkM1S4Row ⟨6, by omega⟩ = true := by unfold checkM1S4Row; rw [b1_comp_6]; exact b1_chk_6

end GodelAscension.Cayley_AC_6_3_BlocksS4_S6
