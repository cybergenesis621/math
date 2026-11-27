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

namespace GodelAscension.Cayley_AC_6_3_BlocksF20_S11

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

def b0_clit_22 : List (Fin 37 × List (Nat × Nat)) := [(⟨0, by omega⟩, [(5, 1)]), (⟨1, by omega⟩, [(24, 2), (33, 1), (35, 3), (29, 2), (28, 1), (21, 4), (39, 2), (36, 2), (19, 1), (13, 2)]), (⟨2, by omega⟩, [(24, 1), (28, 2), (21, 3), (19, 3), (39, 2), (36, 2), (42, 1), (29, 1), (33, 3), (13, 1), (14, 1)]), (⟨3, by omega⟩, [(42, 1), (36, 2), (39, 2), (21, 3), (24, 1), (33, 2), (35, 3), (29, 1), (28, 3), (13, 1)]), (⟨4, by omega⟩, [(55, 2), (68, 2), (48, 4), (33, 1), (70, 1), (19, 3), (59, 2), (53, 1), (13, 2), (69, 1), (47, 1)]), (⟨5, by omega⟩, [(70, 2), (53, 2), (29, 3), (48, 1), (68, 1), (47, 3), (63, 2), (55, 1), (33, 1), (19, 1), (69, 1)]), (⟨6, by omega⟩, [(63, 1), (68, 2), (55, 2), (47, 1), (69, 2), (48, 5), (33, 2), (36, 2), (59, 1), (19, 1), (29, 1)]), (⟨7, by omega⟩, [(42, 2), (36, 2), (29, 2), (19, 3), (24, 2), (28, 1), (21, 4), (33, 1), (39, 2), (35, 1)]), (⟨8, by omega⟩, [(93, 2), (76, 1), (78, 2), (73, 2), (88, 1), (81, 2), (77, 2), (74, 4)]), (⟨9, by omega⟩, [(77, 2), (88, 1), (73, 2), (78, 2), (93, 3), (76, 2), (87, 1), (74, 2)]), (⟨10, by omega⟩, [(35, 1), (29, 1), (24, 1), (21, 1), (33, 1)]), (⟨11, by omega⟩, [(77, 4), (87, 2), (74, 2), (73, 2), (78, 2), (93, 1), (88, 1), (76, 1)]), (⟨12, by omega⟩, [(81, 2), (78, 2), (74, 1), (87, 1), (93, 3), (76, 2), (77, 2), (73, 2)]), (⟨13, by omega⟩, [(70, 2), (59, 1), (53, 2), (19, 1), (63, 1), (48, 3), (69, 2), (29, 3), (36, 2), (33, 2), (47, 1)]), (⟨14, by omega⟩, [(24, 1), (21, 1), (19, 1), (29, 1), (28, 1)]), (⟨15, by omega⟩, [(88, 2), (93, 2), (73, 4), (77, 2), (87, 1), (74, 2), (78, 2), (76, 1)]), (⟨16, by omega⟩, [(87, 1), (93, 1), (74, 3), (88, 1), (81, 2), (77, 2), (78, 4), (73, 2), (76, 1)]), (⟨17, by omega⟩, [(63, 2), (59, 2), (69, 2), (36, 2), (55, 1), (53, 1), (70, 1), (68, 1), (47, 2), (19, 2), (13, 1), (48, 1), (29, 1)]), (⟨18, by omega⟩, [(68, 6), (98, 2), (14, 1)]), (⟨19, by omega⟩, [(59, 2), (53, 2), (63, 2), (68, 2), (36, 2), (55, 2), (70, 2), (33, 2), (48, 2), (13, 1)]), (⟨20, by omega⟩, [(77, 4), (101, 3), (93, 3), (99, 1), (103, 2)]), (⟨21, by omega⟩, [(77, 2), (99, 2), (93, 5), (103, 2), (104, 1)]), (⟨22, by omega⟩, [(93, 4), (103, 2), (104, 1), (77, 2), (99, 3), (101, 3), (5, 1)]), (⟨23, by omega⟩, [(68, 2), (98, 2)]), (⟨24, by omega⟩, [(101, 4), (104, 3), (88, 2), (76, 4)]), (⟨25, by omega⟩, [(88, 6), (101, 4), (76, 4), (104, 1)]), (⟨26, by omega⟩, [(101, 1), (93, 3), (103, 2), (104, 2), (77, 4), (99, 1)]), (⟨27, by omega⟩, [(93, 1), (87, 1), (74, 1)]), (⟨28, by omega⟩, [(70, 2), (63, 2), (105, 2), (39, 2), (35, 2), (47, 2), (102, 1), (98, 1), (53, 1), (42, 1), (100, 1), (24, 1), (69, 1)]), (⟨29, by omega⟩, [(93, 3), (81, 2), (77, 2), (78, 2), (87, 1), (88, 2), (73, 2), (74, 1)]), (⟨30, by omega⟩, [(100, 2), (63, 2), (98, 1), (102, 2), (53, 2), (39, 2), (42, 1), (69, 2), (105, 2), (28, 2)]), (⟨31, by omega⟩, [(102, 3), (24, 3), (70, 2), (47, 1), (105, 1), (69, 2), (39, 2), (35, 1), (53, 2), (63, 1), (28, 2)]), (⟨32, by omega⟩, [(102, 5), (100, 2), (28, 2), (105, 1), (24, 1), (63, 1), (70, 2), (39, 2), (35, 1), (47, 1)]), (⟨33, by omega⟩, [(93, 1), (101, 1), (77, 2)]), (⟨34, by omega⟩, [(42, 2), (53, 1), (105, 2), (35, 3), (102, 4), (100, 2), (70, 1), (47, 1), (28, 1), (69, 1)]), (⟨35, by omega⟩, [(102, 1), (24, 3), (53, 2), (69, 2), (98, 2), (63, 2), (100, 1), (70, 1), (47, 3), (35, 1), (28, 1)]), (⟨36, by omega⟩, [(99, 1), (77, 2)])]
set_option maxHeartbeats 15000000 in theorem b0_comp_22 : ((m1F20RowOrbs ⟨22, by omega⟩).map fun (b, os) => (b, compressOrbs os)) = b0_clit_22 := by decide
set_option maxHeartbeats 15000000 in theorem b0_chk_22 : checkM1F20RowComp ⟨22, by omega⟩ b0_clit_22 = true := by decide
theorem b0_row_22 : checkM1F20Row ⟨22, by omega⟩ = true := by unfold checkM1F20Row; rw [b0_comp_22]; exact b0_chk_22
def b0_clit_23 : List (Fin 37 × List (Nat × Nat)) := [(⟨0, by omega⟩, [(4, 1)]), (⟨1, by omega⟩, [(14, 4), (26, 16)]), (⟨2, by omega⟩, [(38, 8), (26, 8)]), (⟨3, by omega⟩, [(38, 8), (26, 8)]), (⟨4, by omega⟩, [(45, 8), (68, 8)]), (⟨5, by omega⟩, [(68, 8), (45, 8)]), (⟨6, by omega⟩, [(45, 8), (68, 8)]), (⟨7, by omega⟩, [(38, 8), (26, 8)]), (⟨8, by omega⟩, [(45, 4), (75, 8), (26, 8)]), (⟨9, by omega⟩, [(75, 8), (26, 8), (45, 4)]), (⟨10, by omega⟩, [(26, 4), (14, 1)]), (⟨11, by omega⟩, [(75, 8), (45, 4), (26, 8)]), (⟨12, by omega⟩, [(45, 20)]), (⟨13, by omega⟩, [(68, 8), (45, 8)]), (⟨14, by omega⟩, [(14, 1), (26, 4)]), (⟨15, by omega⟩, [(75, 8), (26, 8), (45, 4)]), (⟨16, by omega⟩, [(45, 4), (75, 8), (26, 8)]), (⟨17, by omega⟩, [(68, 8), (45, 8)]), (⟨18, by omega⟩, [(97, 4)]), (⟨19, by omega⟩, [(68, 8), (45, 8)]), (⟨20, by omega⟩, [(14, 4), (68, 16)]), (⟨21, by omega⟩, [(98, 8), (68, 8)]), (⟨22, by omega⟩, [(68, 8), (98, 8)]), (⟨23, by omega⟩, [(97, 4), (4, 1)]), (⟨24, by omega⟩, [(97, 8), (38, 12)]), (⟨25, by omega⟩, [(38, 12), (96, 8)]), (⟨26, by omega⟩, [(68, 8), (98, 8)]), (⟨27, by omega⟩, [(45, 4)]), (⟨28, by omega⟩, [(75, 8), (98, 4)]), (⟨29, by omega⟩, [(45, 4), (75, 8), (26, 8)]), (⟨30, by omega⟩, [(98, 12)]), (⟨31, by omega⟩, [(75, 12), (96, 4)]), (⟨32, by omega⟩, [(96, 4), (75, 12)]), (⟨33, by omega⟩, [(68, 4), (14, 1)]), (⟨34, by omega⟩, [(75, 8), (98, 4)]), (⟨35, by omega⟩, [(98, 4), (75, 8)]), (⟨36, by omega⟩, [(68, 4), (14, 1)])]
set_option maxHeartbeats 15000000 in theorem b0_comp_23 : ((m1F20RowOrbs ⟨23, by omega⟩).map fun (b, os) => (b, compressOrbs os)) = b0_clit_23 := by decide
set_option maxHeartbeats 15000000 in theorem b0_chk_23 : checkM1F20RowComp ⟨23, by omega⟩ b0_clit_23 = true := by decide
theorem b0_row_23 : checkM1F20Row ⟨23, by omega⟩ = true := by unfold checkM1F20Row; rw [b0_comp_23]; exact b0_chk_23

end GodelAscension.Cayley_AC_6_3_BlocksF20_S11
