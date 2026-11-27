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

namespace GodelAscension.Cayley_AC_6_3_BlocksS4_S16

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

def b1_clit_16 : List (Fin 38 × List (Nat × Nat)) := [(⟨0, by omega⟩, [(2, 1)]), (⟨1, by omega⟩, [(32, 2), (29, 2), (15, 2), (27, 2), (36, 2), (13, 1)]), (⟨2, by omega⟩, [(33, 2), (37, 2), (16, 2), (29, 2), (32, 2), (13, 1)]), (⟨3, by omega⟩, [(19, 2), (33, 2), (37, 2), (27, 2), (36, 2), (13, 1)]), (⟨4, by omega⟩, [(55, 2), (51, 2), (50, 2), (48, 2), (46, 2)]), (⟨5, by omega⟩, [(51, 2), (59, 2), (58, 2), (46, 2), (48, 2)]), (⟨6, by omega⟩, [(66, 2), (58, 2), (64, 2), (50, 2)]), (⟨7, by omega⟩, [(11, 4), (8, 6)]), (⟨8, by omega⟩, [(52, 2), (56, 2), (50, 4), (65, 2), (46, 2), (64, 2), (49, 2), (58, 2), (27, 2), (67, 2), (15, 2)]), (⟨9, by omega⟩, [(61, 2), (60, 2), (16, 2), (57, 2), (58, 4), (37, 2), (67, 2), (50, 2), (64, 2), (65, 2), (46, 2)]), (⟨10, by omega⟩, [(19, 4), (37, 2), (33, 2), (16, 4), (36, 2), (32, 2), (15, 4), (29, 2), (27, 2)]), (⟨11, by omega⟩, [(48, 4), (46, 4), (44, 2), (66, 4), (64, 4), (58, 2), (50, 2)]), (⟨12, by omega⟩, [(60, 2), (61, 2), (46, 2), (45, 2), (57, 2), (16, 2), (58, 2), (67, 2), (27, 2), (50, 2), (15, 2), (49, 2)]), (⟨13, by omega⟩, [(45, 2), (46, 2), (57, 2), (16, 2), (58, 2), (37, 2), (56, 2), (52, 2), (49, 2), (15, 2), (65, 2), (50, 2)]), (⟨14, by omega⟩, [(59, 2), (51, 4), (58, 4), (55, 2), (48, 2), (46, 2), (50, 4)]), (⟨15, by omega⟩, [(68, 2)]), (⟨16, by omega⟩, [(43, 4), (2, 1)]), (⟨17, by omega⟩, [(68, 2), (70, 2), (36, 2), (53, 2), (55, 2), (13, 1)]), (⟨18, by omega⟩, [(59, 2), (63, 2), (33, 2), (70, 2), (68, 2), (13, 1)]), (⟨19, by omega⟩, [(59, 2), (51, 4), (55, 2)]), (⟨20, by omega⟩, [(45, 6), (68, 4)]), (⟨21, by omega⟩, [(48, 2), (63, 2), (59, 2), (55, 2), (53, 2), (13, 1)]), (⟨22, by omega⟩, [(43, 2)]), (⟨23, by omega⟩, [(54, 2), (51, 2), (66, 2), (32, 2)]), (⟨24, by omega⟩, [(62, 2), (51, 2), (32, 2), (66, 2)]), (⟨25, by omega⟩, [(48, 2), (46, 2), (50, 2), (58, 2)]), (⟨26, by omega⟩, [(11, 2)]), (⟨27, by omega⟩, [(69, 2), (48, 2), (29, 2)]), (⟨28, by omega⟩, [(11, 6), (43, 6), (8, 6)]), (⟨29, by omega⟩, [(69, 2), (53, 2), (56, 2), (70, 2), (67, 2), (54, 2), (52, 2), (49, 2), (65, 2)]), (⟨30, by omega⟩, [(60, 2), (63, 2), (61, 2), (62, 2), (57, 2), (70, 2), (69, 2), (65, 2), (67, 2)]), (⟨31, by omega⟩, [(60, 2), (45, 2), (46, 4), (61, 2), (37, 2), (58, 2), (56, 2), (52, 2), (50, 2), (64, 2), (27, 2)]), (⟨32, by omega⟩, [(19, 6), (47, 6), (69, 4), (48, 4), (29, 4)]), (⟨33, by omega⟩, [(60, 2), (62, 2), (47, 2), (61, 2), (63, 2), (52, 2), (54, 2), (65, 2), (49, 2)]), (⟨34, by omega⟩, [(47, 2), (62, 2), (60, 2), (57, 2), (54, 2), (56, 2), (53, 2), (52, 2), (67, 2)]), (⟨35, by omega⟩, [(59, 2), (63, 2), (48, 4), (33, 4), (53, 2), (70, 2), (68, 2), (55, 2), (36, 4)]), (⟨36, by omega⟩, [(51, 8), (62, 4), (44, 2), (54, 4), (66, 2), (32, 2)]), (⟨37, by omega⟩, [(63, 2), (61, 2), (47, 2), (57, 2), (70, 2), (69, 2), (49, 2), (56, 2), (53, 2)])]
set_option maxHeartbeats 15000000 in theorem b1_comp_16 : ((m1S4RowOrbs ⟨16, by omega⟩).map fun (b, os) => (b, compressOrbs os)) = b1_clit_16 := by decide
set_option maxHeartbeats 15000000 in theorem b1_chk_16 : checkM1S4RowComp ⟨16, by omega⟩ b1_clit_16 = true := by decide
theorem b1_row_16 : checkM1S4Row ⟨16, by omega⟩ = true := by unfold checkM1S4Row; rw [b1_comp_16]; exact b1_chk_16

end GodelAscension.Cayley_AC_6_3_BlocksS4_S16
