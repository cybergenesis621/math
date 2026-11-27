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

namespace GodelAscension.Cayley_AC_6_3_BlocksS4_S8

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

def b1_clit_8 : List (Fin 38 × List (Nat × Nat)) := [(⟨0, by omega⟩, [(3, 1)]), (⟨1, by omega⟩, [(15, 1), (37, 1), (20, 2), (27, 1), (16, 1), (10, 1), (9, 1), (12, 1)]), (⟨2, by omega⟩, [(23, 2), (31, 1), (25, 1), (22, 1), (40, 1), (11, 3), (8, 1), (12, 1), (9, 1)]), (⟨3, by omega⟩, [(15, 1), (26, 1), (16, 1), (22, 1), (30, 1), (25, 1), (8, 2), (9, 1), (10, 2), (12, 1)]), (⟨4, by omega⟩, [(46, 1), (37, 1), (27, 1), (15, 2), (58, 1), (16, 2), (50, 1), (11, 1)]), (⟨5, by omega⟩, [(45, 1), (58, 1), (50, 1), (49, 2), (67, 1), (57, 2), (65, 1), (8, 2), (43, 1)]), (⟨6, by omega⟩, [(58, 1), (46, 1), (37, 1), (50, 1), (64, 1), (27, 1), (8, 1)]), (⟨7, by omega⟩, [(26, 2), (27, 2), (16, 1), (23, 1), (31, 2), (40, 2), (30, 2), (25, 1), (15, 1), (37, 2), (22, 1), (20, 1), (10, 1), (11, 1), (8, 1), (12, 1), (9, 1)]), (⟨8, by omega⟩, [(82, 6), (80, 1), (94, 1), (90, 1), (3, 1)]), (⟨9, by omega⟩, [(74, 2), (94, 1), (82, 2), (84, 3), (87, 2), (91, 2), (81, 2), (73, 2), (79, 1), (80, 1), (72, 1), (71, 2)]), (⟨10, by omega⟩, [(37, 2), (20, 1), (27, 2), (40, 2), (30, 2), (22, 1), (31, 2), (26, 2), (23, 1), (16, 1), (25, 1), (15, 1), (12, 1), (11, 1), (9, 1), (8, 1), (10, 1)]), (⟨11, by omega⟩, [(65, 1), (67, 1), (50, 1), (58, 2), (57, 1), (16, 1), (46, 2), (45, 1), (61, 2), (60, 2), (52, 1), (37, 1), (64, 1), (56, 1), (8, 1), (43, 2), (11, 2)]), (⟨12, by omega⟩, [(78, 3), (73, 3), (74, 3), (79, 2), (82, 2), (94, 1), (80, 1), (71, 2), (72, 1)]), (⟨13, by omega⟩, [(82, 8), (73, 1), (90, 2), (78, 3), (91, 1), (81, 1), (87, 1), (74, 1), (71, 1), (72, 1)]), (⟨14, by omega⟩, [(61, 1), (52, 2), (56, 2), (64, 1), (46, 2), (27, 1), (67, 1), (49, 1), (58, 1), (15, 1), (65, 1), (50, 2), (60, 1), (45, 1), (43, 2), (8, 1), (11, 2)]), (⟨15, by omega⟩, [(26, 2), (45, 1)]), (⟨16, by omega⟩, [(56, 1), (50, 2), (64, 1), (65, 1), (27, 1), (67, 1), (52, 1), (58, 1), (46, 1), (49, 1), (15, 1)]), (⟨17, by omega⟩, [(81, 1), (73, 1), (78, 1), (87, 1), (74, 1)]), (⟨18, by omega⟩, [(93, 2), (78, 2), (74, 2), (77, 3), (73, 2), (76, 1)]), (⟨19, by omega⟩, [(60, 1), (46, 1), (37, 1), (57, 1), (16, 1), (64, 1), (65, 1), (61, 1), (50, 1), (58, 2), (67, 1)]), (⟨20, by omega⟩, [(45, 4), (75, 5), (26, 3)]), (⟨21, by omega⟩, [(77, 1), (73, 2), (88, 1), (74, 2), (76, 2), (78, 2)]), (⟨22, by omega⟩, [(57, 1), (16, 1), (45, 1), (61, 1), (46, 1), (58, 1), (60, 1), (37, 1)]), (⟨23, by omega⟩, [(79, 1), (91, 1), (84, 1)]), (⟨24, by omega⟩, [(76, 3), (88, 1), (79, 2), (86, 1)]), (⟨25, by omega⟩, [(49, 1), (15, 1), (50, 1), (56, 1), (27, 1), (45, 1), (52, 1), (46, 1)]), (⟨26, by omega⟩, [(16, 1), (23, 1), (25, 1), (15, 1), (22, 1), (20, 1)]), (⟨27, by omega⟩, [(78, 1), (74, 1), (73, 1)]), (⟨28, by omega⟩, [(74, 2), (73, 2), (82, 6), (90, 1), (84, 1), (87, 1), (78, 2), (91, 1), (94, 1), (81, 1), (79, 1), (80, 1)]), (⟨29, by omega⟩, [(49, 1), (22, 2), (30, 2), (40, 2), (60, 1), (52, 1), (67, 1), (31, 2), (25, 2), (61, 1), (23, 2), (65, 1), (56, 1), (57, 1)]), (⟨30, by omega⟩, [(89, 3), (95, 2), (25, 1), (52, 2), (61, 1), (85, 4), (75, 2), (56, 1), (57, 1), (83, 3), (60, 2), (49, 1), (22, 1)]), (⟨31, by omega⟩, [(79, 1), (80, 1), (82, 6), (81, 1), (84, 1), (74, 2), (90, 1), (73, 2), (87, 1), (78, 2), (94, 1), (91, 1)]), (⟨32, by omega⟩, [(78, 2), (77, 3), (76, 1), (74, 2), (73, 2), (87, 2), (93, 4), (88, 2), (81, 2)]), (⟨33, by omega⟩, [(65, 2), (75, 1), (49, 3), (57, 3), (67, 2), (83, 2), (25, 1), (92, 3), (95, 2), (30, 1), (22, 1), (89, 2)]), (⟨34, by omega⟩, [(30, 2), (60, 1), (85, 4), (31, 1), (83, 2), (56, 3), (89, 2), (61, 3), (23, 1), (65, 1), (52, 1), (40, 1), (67, 1), (95, 1)]), (⟨35, by omega⟩, [(87, 2), (93, 4), (81, 2), (88, 2), (73, 2), (74, 2), (77, 3), (76, 1), (78, 2)]), (⟨36, by omega⟩, [(88, 4), (86, 4), (84, 4), (91, 4), (79, 2), (76, 2)]), (⟨37, by omega⟩, [(83, 3), (92, 2), (40, 2), (22, 1), (89, 3), (23, 2), (75, 2), (85, 2), (65, 1), (52, 1), (31, 2), (60, 1), (25, 1), (67, 1)])]
set_option maxHeartbeats 15000000 in theorem b1_comp_8 : ((m1S4RowOrbs ⟨8, by omega⟩).map fun (b, os) => (b, compressOrbs os)) = b1_clit_8 := by decide
set_option maxHeartbeats 15000000 in theorem b1_chk_8 : checkM1S4RowComp ⟨8, by omega⟩ b1_clit_8 = true := by decide
theorem b1_row_8 : checkM1S4Row ⟨8, by omega⟩ = true := by unfold checkM1S4Row; rw [b1_comp_8]; exact b1_chk_8

end GodelAscension.Cayley_AC_6_3_BlocksS4_S8
