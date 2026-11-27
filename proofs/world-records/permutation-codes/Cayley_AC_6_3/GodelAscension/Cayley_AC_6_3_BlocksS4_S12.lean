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

namespace GodelAscension.Cayley_AC_6_3_BlocksS4_S12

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

def b1_clit_12 : List (Fin 38 × List (Nat × Nat)) := [(⟨0, by omega⟩, [(3, 1)]), (⟨1, by omega⟩, [(22, 1), (26, 2), (27, 1), (25, 1), (37, 1), (8, 3), (12, 1), (9, 1)]), (⟨2, by omega⟩, [(16, 1), (40, 1), (30, 2), (15, 1), (31, 1), (9, 1), (11, 1), (10, 3), (12, 1)]), (⟨3, by omega⟩, [(37, 1), (27, 1), (23, 1), (40, 1), (31, 1), (20, 1), (12, 1), (11, 2), (9, 1)]), (⟨4, by omega⟩, [(60, 1), (64, 1), (52, 1), (58, 2), (50, 2), (49, 1), (57, 1), (11, 2), (8, 1)]), (⟨5, by omega⟩, [(61, 1), (46, 1), (56, 1), (67, 2), (65, 2), (15, 1), (16, 1), (43, 2)]), (⟨6, by omega⟩, [(61, 1), (52, 1), (60, 1), (45, 1), (56, 1), (46, 1), (43, 1), (11, 1)]), (⟨7, by omega⟩, [(30, 1), (16, 2), (25, 2), (15, 2), (37, 1), (23, 2), (26, 1), (31, 1), (20, 2), (22, 2), (27, 1), (40, 1), (8, 1), (12, 1), (10, 1), (11, 1), (9, 1)]), (⟨8, by omega⟩, [(82, 2), (78, 3), (73, 3), (79, 2), (74, 3), (94, 1), (80, 1), (72, 1), (71, 2)]), (⟨9, by omega⟩, [(78, 3), (82, 8), (74, 1), (90, 2), (81, 1), (73, 1), (87, 1), (91, 1), (71, 1), (72, 1)]), (⟨10, by omega⟩, [(15, 2), (20, 2), (26, 1), (31, 1), (25, 2), (22, 2), (30, 1), (37, 1), (23, 2), (40, 1), (27, 1), (16, 2), (8, 1), (11, 1), (10, 1), (9, 1), (12, 1)]), (⟨11, by omega⟩, [(50, 2), (49, 1), (65, 1), (15, 1), (16, 1), (57, 1), (37, 2), (46, 2), (58, 2), (56, 1), (45, 1), (27, 1), (52, 1), (64, 1), (8, 2), (11, 1), (43, 1)]), (⟨12, by omega⟩, [(74, 2), (79, 1), (82, 4), (73, 2), (81, 1), (91, 2), (87, 1), (71, 2), (3, 1)]), (⟨13, by omega⟩, [(80, 2), (84, 3), (82, 4), (87, 1), (90, 1), (94, 2), (81, 1), (72, 1)]), (⟨14, by omega⟩, [(45, 1), (60, 1), (50, 2), (64, 1), (37, 1), (27, 2), (49, 1), (57, 1), (15, 1), (16, 1), (67, 1), (58, 2), (46, 2), (61, 1), (8, 2), (43, 1), (11, 1)]), (⟨15, by omega⟩, [(45, 1), (75, 2)]), (⟨16, by omega⟩, [(45, 1), (27, 1), (61, 1), (57, 1), (16, 1), (50, 1), (58, 1), (46, 1), (67, 1), (60, 1), (15, 1), (49, 1)]), (⟨17, by omega⟩, [(77, 2), (73, 2), (87, 1), (76, 3), (74, 2), (81, 1)]), (⟨18, by omega⟩, [(93, 2), (88, 2), (77, 1), (78, 3), (73, 1), (74, 1)]), (⟨19, by omega⟩, [(52, 1), (58, 1), (46, 1), (49, 1), (15, 1), (37, 1), (57, 1), (56, 1), (16, 1), (45, 1), (65, 1), (50, 1)]), (⟨20, by omega⟩, [(75, 3), (45, 4), (26, 5)]), (⟨21, by omega⟩, [(81, 1), (87, 1), (78, 1), (93, 2), (74, 1), (73, 1), (77, 2)]), (⟨22, by omega⟩, [(65, 1), (50, 1), (56, 1), (64, 1), (52, 1), (58, 1), (46, 1), (37, 1)]), (⟨23, by omega⟩, [(86, 1), (84, 3), (91, 2), (76, 1), (79, 1)]), (⟨24, by omega⟩, [(88, 3), (91, 1), (86, 2)]), (⟨25, by omega⟩, [(67, 1), (58, 1), (46, 1), (60, 1), (64, 1), (50, 1), (61, 1), (27, 1)]), (⟨26, by omega⟩, [(27, 1), (40, 1), (31, 1), (26, 1), (30, 1), (37, 1)]), (⟨27, by omega⟩, [(87, 1), (93, 2), (77, 1), (88, 1), (81, 1)]), (⟨28, by omega⟩, [(87, 1), (78, 2), (82, 6), (74, 2), (73, 2), (90, 1), (84, 1), (94, 1), (91, 1), (79, 1), (81, 1), (80, 1)]), (⟨29, by omega⟩, [(83, 3), (65, 1), (23, 2), (57, 2), (85, 4), (89, 3), (25, 1), (31, 1), (95, 2), (40, 1), (49, 2), (67, 1), (22, 1)]), (⟨30, by omega⟩, [(75, 2), (92, 4), (67, 2), (31, 1), (89, 2), (56, 2), (83, 2), (65, 2), (30, 2), (60, 1), (52, 1), (61, 2), (40, 1)]), (⟨31, by omega⟩, [(73, 2), (82, 6), (94, 1), (78, 2), (91, 1), (81, 1), (79, 1), (80, 1), (84, 1), (90, 1), (74, 2), (87, 1)]), (⟨32, by omega⟩, [(76, 1), (74, 3), (78, 3), (77, 2), (73, 3), (88, 1), (81, 1), (93, 2), (87, 1)]), (⟨33, by omega⟩, [(85, 1), (89, 4), (30, 1), (83, 4), (25, 2), (22, 2), (75, 2), (61, 1), (56, 1), (52, 1), (60, 1), (23, 1)]), (⟨34, by omega⟩, [(49, 1), (40, 3), (65, 1), (52, 2), (23, 2), (85, 3), (95, 1), (60, 2), (92, 1), (31, 3), (57, 1), (67, 1), (22, 1), (75, 1), (25, 1)]), (⟨35, by omega⟩, [(77, 2), (93, 2), (74, 3), (73, 3), (76, 1), (78, 3), (88, 1), (81, 1), (87, 1)]), (⟨36, by omega⟩, [(76, 4), (84, 2), (86, 2), (79, 4), (88, 2), (91, 2)]), (⟨37, by omega⟩, [(57, 2), (95, 2), (60, 1), (61, 2), (83, 1), (85, 2), (49, 2), (67, 1), (56, 2), (30, 2), (25, 1), (22, 1), (89, 1), (52, 1), (65, 1)])]
set_option maxHeartbeats 15000000 in theorem b1_comp_12 : ((m1S4RowOrbs ⟨12, by omega⟩).map fun (b, os) => (b, compressOrbs os)) = b1_clit_12 := by decide
set_option maxHeartbeats 15000000 in theorem b1_chk_12 : checkM1S4RowComp ⟨12, by omega⟩ b1_clit_12 = true := by decide
theorem b1_row_12 : checkM1S4Row ⟨12, by omega⟩ = true := by unfold checkM1S4Row; rw [b1_comp_12]; exact b1_chk_12

end GodelAscension.Cayley_AC_6_3_BlocksS4_S12
