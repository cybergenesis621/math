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

namespace GodelAscension.Cayley_AC_6_3_BlocksS4_S22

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

def b1_clit_22 : List (Fin 38 × List (Nat × Nat)) := [(⟨0, by omega⟩, [(2, 1)]), (⟨1, by omega⟩, [(19, 3), (37, 3), (33, 3), (16, 3)]), (⟨2, by omega⟩, [(15, 3), (27, 3), (36, 3), (19, 3)]), (⟨3, by omega⟩, [(29, 3), (32, 3), (15, 3), (16, 3)]), (⟨4, by omega⟩, [(59, 3), (58, 3), (51, 3)]), (⟨5, by omega⟩, [(51, 3), (50, 3), (55, 3)]), (⟨6, by omega⟩, [(46, 3), (48, 3), (44, 1)]), (⟨7, by omega⟩, [(11, 6), (8, 3)]), (⟨8, by omega⟩, [(61, 3), (16, 3), (60, 3), (46, 3), (45, 3), (57, 3), (37, 3), (58, 3)]), (⟨9, by omega⟩, [(56, 3), (15, 3), (52, 3), (27, 3), (50, 3), (49, 3), (46, 3), (45, 3)]), (⟨10, by omega⟩, [(29, 3), (32, 3), (27, 3), (36, 3), (13, 3), (37, 3), (33, 3)]), (⟨11, by omega⟩, [(50, 6), (66, 3), (64, 3), (58, 6), (46, 3), (48, 3)]), (⟨12, by omega⟩, [(56, 3), (65, 3), (64, 3), (50, 3), (52, 3), (46, 3), (37, 3), (58, 3)]), (⟨13, by omega⟩, [(64, 3), (58, 3), (46, 3), (27, 3), (67, 3), (50, 3), (60, 3), (61, 3)]), (⟨14, by omega⟩, [(51, 6), (46, 3), (55, 3), (48, 3), (59, 3)]), (⟨15, by omega⟩, [(45, 3)]), (⟨16, by omega⟩, [(43, 3)]), (⟨17, by omega⟩, [(59, 3), (48, 3), (63, 3), (33, 3)]), (⟨18, by omega⟩, [(55, 3), (36, 3), (53, 3), (48, 3)]), (⟨19, by omega⟩, [(46, 3), (50, 3), (48, 3), (58, 3)]), (⟨20, by omega⟩, [(68, 6), (45, 3)]), (⟨21, by omega⟩, [(68, 3), (70, 3), (36, 3), (33, 3)]), (⟨22, by omega⟩, [(43, 3), (2, 1)]), (⟨23, by omega⟩, [(62, 3), (51, 3), (44, 1)]), (⟨24, by omega⟩, [(54, 3), (51, 3), (44, 1)]), (⟨25, by omega⟩, [(66, 3), (64, 3), (44, 1)]), (⟨26, by omega⟩, [(8, 3)]), (⟨27, by omega⟩, [(19, 3), (47, 3)]), (⟨28, by omega⟩, [(43, 6), (11, 6), (8, 6)]), (⟨29, by omega⟩, [(62, 3), (61, 3), (60, 3), (63, 3), (47, 3), (57, 3)]), (⟨30, by omega⟩, [(53, 3), (52, 3), (56, 3), (54, 3), (49, 3), (47, 3)]), (⟨31, by omega⟩, [(65, 3), (58, 3), (50, 3), (15, 3), (67, 3), (49, 3), (16, 3), (57, 3)]), (⟨32, by omega⟩, [(69, 6), (48, 6), (29, 6), (19, 3), (47, 3)]), (⟨33, by omega⟩, [(70, 3), (53, 3), (69, 3), (67, 3), (56, 3), (57, 3)]), (⟨34, by omega⟩, [(69, 3), (70, 3), (65, 3), (49, 3), (63, 3), (61, 3)]), (⟨35, by omega⟩, [(70, 3), (55, 3), (68, 3), (53, 3), (13, 3), (63, 3), (59, 3)]), (⟨36, by omega⟩, [(54, 3), (32, 6), (51, 6), (66, 6), (62, 3)]), (⟨37, by omega⟩, [(67, 3), (52, 3), (54, 3), (65, 3), (60, 3), (62, 3)])]
set_option maxHeartbeats 15000000 in theorem b1_comp_22 : ((m1S4RowOrbs ⟨22, by omega⟩).map fun (b, os) => (b, compressOrbs os)) = b1_clit_22 := by decide
set_option maxHeartbeats 15000000 in theorem b1_chk_22 : checkM1S4RowComp ⟨22, by omega⟩ b1_clit_22 = true := by decide
theorem b1_row_22 : checkM1S4Row ⟨22, by omega⟩ = true := by unfold checkM1S4Row; rw [b1_comp_22]; exact b1_chk_22

end GodelAscension.Cayley_AC_6_3_BlocksS4_S22
