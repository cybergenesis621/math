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

namespace GodelAscension.Cayley_AC_6_3_BlocksS4_S11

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

def b1_clit_11 : List (Fin 38 × List (Nat × Nat)) := [(⟨0, by omega⟩, [(2, 1)]), (⟨1, by omega⟩, [(16, 1), (29, 1), (32, 1), (19, 1), (37, 1), (33, 1), (8, 1), (11, 2)]), (⟨2, by omega⟩, [(19, 1), (36, 1), (27, 1), (15, 1), (32, 1), (29, 1), (11, 2), (8, 1)]), (⟨3, by omega⟩, [(36, 1), (27, 1), (15, 1), (37, 1), (33, 1), (16, 1), (8, 1)]), (⟨4, by omega⟩, [(59, 1), (58, 2), (51, 1), (48, 1), (46, 1), (66, 1), (50, 1), (64, 1), (43, 1)]), (⟨5, by omega⟩, [(51, 1), (50, 2), (55, 1), (46, 1), (48, 1), (64, 1), (66, 1), (58, 1), (43, 1)]), (⟨6, by omega⟩, [(51, 2), (55, 1), (59, 1), (48, 1), (46, 1), (43, 1)]), (⟨7, by omega⟩, [(37, 2), (33, 2), (29, 2), (32, 2), (13, 3), (36, 2), (27, 2), (8, 3)]), (⟨8, by omega⟩, [(60, 2), (58, 2), (61, 2), (64, 1), (46, 2), (67, 1), (45, 1), (56, 1), (52, 1), (57, 1), (37, 1), (50, 1), (65, 1), (16, 1), (43, 2), (8, 1), (11, 2)]), (⟨9, by omega⟩, [(46, 2), (15, 1), (45, 1), (56, 2), (52, 2), (49, 1), (50, 2), (27, 1), (65, 1), (60, 1), (58, 1), (61, 1), (67, 1), (64, 1), (43, 2), (11, 2), (8, 1)]), (⟨10, by omega⟩, [(19, 4), (27, 1), (15, 4), (36, 1), (33, 1), (16, 4), (29, 1), (32, 1), (37, 1), (11, 2)]), (⟨11, by omega⟩, [(48, 4), (44, 1), (46, 4), (59, 1), (51, 2), (55, 1), (43, 2), (2, 1)]), (⟨12, by omega⟩, [(50, 2), (49, 1), (56, 1), (15, 1), (27, 1), (52, 1), (37, 2), (58, 2), (64, 1), (65, 1), (46, 2), (45, 1), (16, 1), (57, 1), (11, 1), (8, 2), (43, 1)]), (⟨13, by omega⟩, [(45, 1), (49, 1), (46, 2), (50, 2), (15, 1), (27, 2), (60, 1), (57, 1), (37, 1), (16, 1), (61, 1), (58, 2), (67, 1), (64, 1), (11, 1), (8, 2), (43, 1)]), (⟨14, by omega⟩, [(50, 4), (51, 2), (55, 1), (66, 1), (64, 1), (58, 4), (59, 1), (43, 1)]), (⟨15, by omega⟩, [(45, 1), (68, 2)]), (⟨16, by omega⟩, [(48, 2), (58, 1), (46, 2), (44, 1), (50, 1), (66, 2), (64, 2)]), (⟨17, by omega⟩, [(68, 1), (33, 1), (70, 1), (47, 1), (19, 1), (48, 2), (59, 1), (69, 2), (63, 1), (29, 1)]), (⟨18, by omega⟩, [(53, 1), (48, 2), (55, 1), (47, 1), (19, 1), (36, 1), (69, 2), (70, 1), (29, 1), (68, 1)]), (⟨19, by omega⟩, [(55, 1), (51, 2), (48, 1), (46, 1), (58, 2), (59, 1), (50, 2)]), (⟨20, by omega⟩, [(45, 5), (68, 4)]), (⟨21, by omega⟩, [(53, 1), (55, 1), (36, 1), (59, 1), (63, 1), (33, 1), (19, 1), (47, 1), (29, 2), (48, 2)]), (⟨22, by omega⟩, [(66, 1), (64, 1), (50, 2), (58, 2), (48, 1), (46, 1)]), (⟨23, by omega⟩, [(62, 2), (51, 3), (54, 1), (66, 1), (32, 1)]), (⟨24, by omega⟩, [(54, 2), (51, 3), (66, 1), (62, 1), (32, 1)]), (⟨25, by omega⟩, [(48, 1), (46, 1), (55, 1), (51, 2), (59, 1)]), (⟨26, by omega⟩, [(27, 1), (36, 1), (33, 1), (29, 1), (32, 1), (37, 1)]), (⟨27, by omega⟩, [(55, 1), (53, 1), (63, 1), (68, 1), (70, 1), (59, 1)]), (⟨28, by omega⟩, [(57, 3), (50, 3), (16, 3), (58, 3), (65, 3), (67, 3), (49, 3), (15, 3)]), (⟨29, by omega⟩, [(63, 2), (69, 2), (61, 2), (70, 2), (65, 1), (47, 1), (53, 1), (52, 1), (56, 1), (54, 1), (57, 1), (60, 2), (62, 2), (67, 1)]), (⟨30, by omega⟩, [(47, 1), (56, 2), (52, 2), (53, 2), (54, 2), (49, 1), (70, 2), (62, 1), (61, 1), (67, 1), (69, 2), (63, 1), (65, 1), (60, 1)]), (⟨31, by omega⟩, [(45, 2), (52, 2), (46, 4), (27, 2), (56, 2), (50, 2), (61, 2), (58, 2), (64, 2), (60, 2), (37, 2)]), (⟨32, by omega⟩, [(47, 3), (19, 3), (63, 2), (68, 2), (59, 2), (70, 2), (13, 3), (55, 2), (53, 2)]), (⟨33, by omega⟩, [(54, 1), (49, 1), (52, 1), (53, 2), (56, 2), (60, 1), (62, 1), (67, 2), (65, 1), (47, 1), (61, 1), (57, 2), (63, 1)]), (⟨34, by omega⟩, [(47, 1), (53, 1), (56, 1), (49, 2), (62, 1), (63, 2), (60, 1), (57, 1), (61, 2), (52, 1), (54, 1), (67, 1), (65, 2)]), (⟨35, by omega⟩, [(48, 6), (36, 4), (55, 1), (53, 1), (69, 2), (29, 2), (63, 1), (33, 4), (68, 1), (70, 1), (59, 1)]), (⟨36, by omega⟩, [(44, 2), (54, 3), (51, 6), (62, 3), (66, 4), (32, 4)]), (⟨37, by omega⟩, [(47, 2), (49, 2), (54, 1), (52, 1), (57, 2), (69, 2), (70, 2), (67, 1), (60, 1), (65, 1), (62, 1)])]
set_option maxHeartbeats 15000000 in theorem b1_comp_11 : ((m1S4RowOrbs ⟨11, by omega⟩).map fun (b, os) => (b, compressOrbs os)) = b1_clit_11 := by decide
set_option maxHeartbeats 15000000 in theorem b1_chk_11 : checkM1S4RowComp ⟨11, by omega⟩ b1_clit_11 = true := by decide
theorem b1_row_11 : checkM1S4Row ⟨11, by omega⟩ = true := by unfold checkM1S4Row; rw [b1_comp_11]; exact b1_chk_11

end GodelAscension.Cayley_AC_6_3_BlocksS4_S11
