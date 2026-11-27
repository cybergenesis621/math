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

namespace GodelAscension.Cayley_AC_6_3_BlocksS4_S5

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

def b1_clit_5 : List (Fin 38 × List (Nat × Nat)) := [(⟨0, by omega⟩, [(2, 1)]), (⟨1, by omega⟩, [(13, 2), (33, 2), (36, 2), (8, 4)]), (⟨2, by omega⟩, [(37, 2), (27, 2)]), (⟨3, by omega⟩, [(32, 2), (13, 1), (29, 2), (11, 2), (8, 2)]), (⟨4, by omega⟩, [(48, 4), (66, 2), (44, 2), (43, 2)]), (⟨5, by omega⟩, [(46, 4), (64, 2), (2, 1)]), (⟨6, by omega⟩, [(58, 2), (50, 2)]), (⟨7, by omega⟩, [(32, 2), (16, 2), (37, 2), (29, 2), (33, 2), (15, 2), (27, 2), (36, 2), (19, 2), (11, 2)]), (⟨8, by omega⟩, [(65, 2), (58, 2), (57, 4), (67, 2), (50, 2), (49, 4), (45, 2), (43, 2), (8, 4)]), (⟨9, by omega⟩, [(50, 2), (37, 2), (16, 4), (58, 2), (27, 2), (15, 4), (46, 2), (11, 2)]), (⟨10, by omega⟩, [(29, 2), (16, 2), (33, 2), (32, 2), (37, 2), (15, 2), (36, 2), (27, 2), (19, 2), (11, 2)]), (⟨11, by omega⟩, [(64, 2), (50, 4), (66, 2), (46, 2), (51, 2), (58, 2), (48, 2), (55, 2), (43, 2)]), (⟨12, by omega⟩, [(65, 4), (46, 2), (67, 4), (61, 2), (16, 2), (56, 2), (15, 2), (43, 4)]), (⟨13, by omega⟩, [(58, 4), (60, 2), (57, 2), (50, 4), (64, 2), (52, 2), (49, 2), (11, 4), (8, 2)]), (⟨14, by omega⟩, [(48, 2), (59, 2), (58, 4), (66, 2), (64, 2), (46, 2), (51, 2), (50, 2), (43, 2)]), (⟨15, by omega⟩, [(45, 2)]), (⟨16, by omega⟩, [(59, 2), (58, 2), (46, 2), (51, 2), (48, 2)]), (⟨17, by omega⟩, [(63, 2), (13, 2), (48, 2), (47, 4), (53, 2)]), (⟨18, by omega⟩, [(59, 2), (29, 2), (19, 4), (55, 2)]), (⟨19, by omega⟩, [(51, 2), (50, 2), (48, 2), (55, 2), (46, 2)]), (⟨20, by omega⟩, [(68, 6), (45, 4)]), (⟨21, by omega⟩, [(70, 2), (13, 1), (68, 2), (69, 2), (47, 2), (19, 2)]), (⟨22, by omega⟩, [(50, 2), (51, 2), (55, 2)]), (⟨23, by omega⟩, [(66, 2), (62, 2), (54, 2), (44, 2)]), (⟨24, by omega⟩, [(32, 2), (51, 4)]), (⟨25, by omega⟩, [(58, 2), (59, 2), (51, 2)]), (⟨26, by omega⟩, [(16, 2), (15, 2), (19, 2)]), (⟨27, by omega⟩, [(33, 2), (36, 2), (48, 2)]), (⟨28, by omega⟩, [(46, 4), (60, 2), (37, 2), (64, 2), (61, 2), (58, 2), (56, 2), (27, 2), (52, 2), (50, 2), (45, 2)]), (⟨29, by omega⟩, [(67, 2), (62, 2), (57, 4), (65, 2), (63, 2), (54, 2), (49, 4), (53, 2), (47, 4)]), (⟨30, by omega⟩, [(60, 2), (61, 2), (52, 2), (56, 2)]), (⟨31, by omega⟩, [(64, 2), (61, 2), (58, 2), (46, 4), (60, 2), (37, 2), (52, 2), (50, 2), (56, 2), (27, 2), (45, 2)]), (⟨32, by omega⟩, [(69, 2), (29, 2), (48, 4), (70, 2), (59, 2), (33, 2), (68, 2), (63, 2), (55, 2), (53, 2), (36, 2)]), (⟨33, by omega⟩, [(70, 6), (67, 2), (65, 2), (63, 2), (62, 2), (54, 2), (53, 2)]), (⟨34, by omega⟩, [(69, 6), (61, 2), (57, 2), (60, 2), (49, 2), (52, 2), (56, 2), (47, 2)]), (⟨35, by omega⟩, [(68, 2), (63, 2), (33, 2), (69, 2), (48, 4), (29, 2), (70, 2), (59, 2), (36, 2), (53, 2), (55, 2)]), (⟨36, by omega⟩, [(66, 4), (51, 8), (62, 4), (32, 4), (54, 4)]), (⟨37, by omega⟩, [(62, 2), (63, 2), (65, 2), (60, 2), (61, 2), (67, 2), (56, 2), (53, 2), (54, 2), (52, 2)])]
set_option maxHeartbeats 15000000 in theorem b1_comp_5 : ((m1S4RowOrbs ⟨5, by omega⟩).map fun (b, os) => (b, compressOrbs os)) = b1_clit_5 := by decide
set_option maxHeartbeats 15000000 in theorem b1_chk_5 : checkM1S4RowComp ⟨5, by omega⟩ b1_clit_5 = true := by decide
theorem b1_row_5 : checkM1S4Row ⟨5, by omega⟩ = true := by unfold checkM1S4Row; rw [b1_comp_5]; exact b1_chk_5

end GodelAscension.Cayley_AC_6_3_BlocksS4_S5
