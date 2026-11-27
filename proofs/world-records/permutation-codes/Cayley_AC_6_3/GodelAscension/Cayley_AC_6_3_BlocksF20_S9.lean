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

namespace GodelAscension.Cayley_AC_6_3_BlocksF20_S9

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

def b0_clit_18 : List (Fin 37 × List (Nat × Nat)) := [(⟨0, by omega⟩, [(4, 1)]), (⟨1, by omega⟩, [(38, 8), (26, 8)]), (⟨2, by omega⟩, [(14, 2), (26, 12), (38, 4)]), (⟨3, by omega⟩, [(38, 4), (26, 12), (14, 2)]), (⟨4, by omega⟩, [(68, 8), (45, 8)]), (⟨5, by omega⟩, [(68, 8), (45, 8)]), (⟨6, by omega⟩, [(68, 8), (45, 8)]), (⟨7, by omega⟩, [(38, 4), (26, 12), (14, 2)]), (⟨8, by omega⟩, [(75, 6), (45, 8), (26, 6)]), (⟨9, by omega⟩, [(75, 6), (26, 6), (45, 8)]), (⟨10, by omega⟩, [(26, 2), (38, 2)]), (⟨11, by omega⟩, [(75, 6), (45, 8), (26, 6)]), (⟨12, by omega⟩, [(75, 10), (26, 10)]), (⟨13, by omega⟩, [(68, 8), (45, 8)]), (⟨14, by omega⟩, [(38, 2), (26, 2)]), (⟨15, by omega⟩, [(75, 6), (45, 8), (26, 6)]), (⟨16, by omega⟩, [(75, 6), (45, 8), (26, 6)]), (⟨17, by omega⟩, [(45, 8), (68, 8)]), (⟨18, by omega⟩, [(97, 6), (4, 1)]), (⟨19, by omega⟩, [(45, 8), (68, 8)]), (⟨20, by omega⟩, [(98, 8), (68, 8)]), (⟨21, by omega⟩, [(14, 2), (68, 12), (98, 4)]), (⟨22, by omega⟩, [(98, 4), (68, 12), (14, 2)]), (⟨23, by omega⟩, [(97, 2)]), (⟨24, by omega⟩, [(96, 6), (97, 2), (38, 12)]), (⟨25, by omega⟩, [(96, 2), (38, 12), (97, 6)]), (⟨26, by omega⟩, [(68, 12), (98, 4), (14, 2)]), (⟨27, by omega⟩, [(26, 2), (75, 2)]), (⟨28, by omega⟩, [(96, 2), (98, 4), (75, 8)]), (⟨29, by omega⟩, [(75, 6), (45, 8), (26, 6)]), (⟨30, by omega⟩, [(75, 12), (96, 2)]), (⟨31, by omega⟩, [(75, 6), (98, 6)]), (⟨32, by omega⟩, [(98, 6), (75, 6)]), (⟨33, by omega⟩, [(98, 2), (68, 2)]), (⟨34, by omega⟩, [(98, 4), (75, 8), (96, 2)]), (⟨35, by omega⟩, [(96, 2), (75, 8), (98, 4)]), (⟨36, by omega⟩, [(98, 2), (68, 2)])]
set_option maxHeartbeats 15000000 in theorem b0_comp_18 : ((m1F20RowOrbs ⟨18, by omega⟩).map fun (b, os) => (b, compressOrbs os)) = b0_clit_18 := by decide
set_option maxHeartbeats 15000000 in theorem b0_chk_18 : checkM1F20RowComp ⟨18, by omega⟩ b0_clit_18 = true := by decide
theorem b0_row_18 : checkM1F20Row ⟨18, by omega⟩ = true := by unfold checkM1F20Row; rw [b0_comp_18]; exact b0_chk_18
def b0_clit_19 : List (Fin 37 × List (Nat × Nat)) := [(⟨0, by omega⟩, [(2, 1)]), (⟨1, by omega⟩, [(19, 2), (37, 2), (16, 2), (36, 2), (15, 2), (32, 2), (29, 2), (33, 2), (27, 2), (13, 1)]), (⟨2, by omega⟩, [(19, 2), (37, 2), (33, 2), (16, 2), (27, 2), (32, 2), (15, 2), (29, 2), (36, 2), (13, 1)]), (⟨3, by omega⟩, [(19, 2), (33, 2), (16, 2), (29, 2), (36, 2), (27, 2), (15, 2), (37, 2), (32, 2), (13, 1)]), (⟨4, by omega⟩, [(59, 2), (51, 4), (58, 2), (55, 2), (48, 2), (50, 2), (46, 2)]), (⟨5, by omega⟩, [(59, 2), (58, 2), (51, 4), (46, 2), (50, 2), (55, 2), (48, 2)]), (⟨6, by omega⟩, [(46, 3), (48, 3), (66, 3), (64, 3), (50, 3), (58, 3), (44, 1)]), (⟨7, by omega⟩, [(11, 4), (8, 4)]), (⟨8, by omega⟩, [(46, 2), (61, 1), (16, 1), (58, 2), (49, 1), (50, 2), (64, 1), (60, 1), (52, 1), (45, 1), (56, 1), (67, 1), (37, 1), (27, 1), (57, 1), (65, 1), (15, 1)]), (⟨9, by omega⟩, [(46, 2), (60, 1), (16, 1), (37, 1), (56, 1), (67, 1), (61, 1), (45, 1), (52, 1), (65, 1), (15, 1), (50, 2), (58, 2), (27, 1), (64, 1), (57, 1), (49, 1)]), (⟨10, by omega⟩, [(11, 1), (8, 1)]), (⟨11, by omega⟩, [(61, 1), (45, 1), (16, 1), (37, 1), (58, 2), (15, 1), (50, 2), (46, 2), (64, 1), (27, 1), (60, 1), (52, 1), (56, 1), (57, 1), (65, 1), (49, 1), (67, 1)]), (⟨12, by omega⟩, [(45, 1), (61, 1), (57, 1), (58, 2), (60, 1), (46, 2), (65, 1), (56, 1), (15, 1), (50, 2), (52, 1), (37, 1), (64, 1), (27, 1), (16, 1), (67, 1), (49, 1)]), (⟨13, by omega⟩, [(48, 3), (46, 3), (44, 1), (58, 3), (64, 3), (66, 3), (50, 3)]), (⟨14, by omega⟩, [(11, 1), (8, 1)]), (⟨15, by omega⟩, [(45, 1), (60, 1), (57, 1), (37, 1), (61, 1), (52, 1), (56, 1), (67, 1), (65, 1), (49, 1), (46, 2), (64, 1), (27, 1), (58, 2), (50, 2), (16, 1), (15, 1)]), (⟨16, by omega⟩, [(60, 1), (46, 2), (57, 1), (58, 2), (45, 1), (52, 1), (27, 1), (56, 1), (61, 1), (50, 2), (49, 1), (37, 1), (64, 1), (16, 1), (15, 1), (65, 1), (67, 1)]), (⟨17, by omega⟩, [(51, 4), (58, 2), (59, 2), (55, 2), (50, 2), (48, 2), (46, 2)]), (⟨18, by omega⟩, [(45, 4), (68, 4)]), (⟨19, by omega⟩, [(43, 6), (2, 1)]), (⟨20, by omega⟩, [(48, 2), (59, 2), (33, 2), (63, 2), (55, 2), (53, 2), (36, 2), (70, 2), (68, 2), (13, 1)]), (⟨21, by omega⟩, [(48, 2), (59, 2), (63, 2), (33, 2), (53, 2), (55, 2), (68, 2), (70, 2), (36, 2), (13, 1)]), (⟨22, by omega⟩, [(63, 2), (48, 2), (33, 2), (59, 2), (70, 2), (68, 2), (53, 2), (55, 2), (36, 2), (13, 1)]), (⟨23, by omega⟩, [(45, 2), (68, 2)]), (⟨24, by omega⟩, [(62, 3), (51, 6), (44, 1), (54, 3), (66, 3), (32, 3)]), (⟨25, by omega⟩, [(51, 6), (62, 3), (54, 3), (32, 3), (66, 3), (44, 1)]), (⟨26, by omega⟩, [(19, 4), (47, 4), (69, 4), (48, 4), (29, 4)]), (⟨27, by omega⟩, [(8, 1), (11, 1), (43, 1)]), (⟨28, by omega⟩, [(61, 1), (62, 1), (57, 1), (47, 1), (49, 1), (65, 1), (67, 1), (60, 1), (52, 1), (56, 1), (69, 1), (63, 1), (70, 1), (53, 1), (54, 1)]), (⟨29, by omega⟩, [(11, 5), (43, 5), (8, 5)]), (⟨30, by omega⟩, [(60, 1), (47, 1), (61, 1), (57, 1), (63, 1), (54, 1), (69, 1), (53, 1), (70, 1), (52, 1), (62, 1), (56, 1), (49, 1), (67, 1), (65, 1)]), (⟨31, by omega⟩, [(62, 1), (63, 1), (52, 1), (53, 1), (56, 1), (61, 1), (54, 1), (67, 1), (47, 1), (60, 1), (69, 1), (70, 1), (57, 1), (65, 1), (49, 1)]), (⟨32, by omega⟩, [(61, 1), (60, 1), (70, 1), (52, 1), (54, 1), (47, 1), (62, 1), (63, 1), (69, 1), (53, 1), (56, 1), (65, 1), (57, 1), (49, 1), (67, 1)]), (⟨33, by omega⟩, [(47, 1), (19, 1), (29, 1), (69, 1), (48, 1)]), (⟨34, by omega⟩, [(63, 1), (47, 1), (62, 1), (57, 1), (60, 1), (61, 1), (53, 1), (70, 1), (56, 1), (65, 1), (52, 1), (54, 1), (69, 1), (67, 1), (49, 1)]), (⟨35, by omega⟩, [(63, 1), (47, 1), (60, 1), (62, 1), (56, 1), (69, 1), (70, 1), (54, 1), (53, 1), (49, 1), (61, 1), (52, 1), (67, 1), (57, 1), (65, 1)]), (⟨36, by omega⟩, [(19, 1), (69, 1), (47, 1), (29, 1), (48, 1)])]
set_option maxHeartbeats 15000000 in theorem b0_comp_19 : ((m1F20RowOrbs ⟨19, by omega⟩).map fun (b, os) => (b, compressOrbs os)) = b0_clit_19 := by decide
set_option maxHeartbeats 15000000 in theorem b0_chk_19 : checkM1F20RowComp ⟨19, by omega⟩ b0_clit_19 = true := by decide
theorem b0_row_19 : checkM1F20Row ⟨19, by omega⟩ = true := by unfold checkM1F20Row; rw [b0_comp_19]; exact b0_chk_19

end GodelAscension.Cayley_AC_6_3_BlocksF20_S9
