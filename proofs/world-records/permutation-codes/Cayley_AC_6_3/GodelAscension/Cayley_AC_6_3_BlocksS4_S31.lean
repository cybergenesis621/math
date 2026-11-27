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

namespace GodelAscension.Cayley_AC_6_3_BlocksS4_S31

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

def b1_clit_31 : List (Fin 38 × List (Nat × Nat)) := [(⟨0, by omega⟩, [(3, 1)]), (⟨1, by omega⟩, [(25, 1), (30, 1), (22, 1), (15, 1), (37, 1), (20, 1), (31, 1), (40, 1), (26, 1), (27, 1), (23, 1), (16, 1)]), (⟨2, by omega⟩, [(22, 1), (40, 1), (23, 1), (16, 1), (26, 1), (15, 1), (30, 1), (31, 1), (27, 1), (37, 1), (25, 1), (20, 1)]), (⟨3, by omega⟩, [(25, 1), (31, 1), (23, 1), (16, 1), (27, 1), (20, 1), (30, 1), (40, 1), (26, 1), (37, 1), (22, 1), (15, 1)]), (⟨4, by omega⟩, [(46, 2), (37, 1), (27, 1), (52, 1), (61, 1), (60, 1), (45, 1), (58, 1), (64, 1), (56, 1), (50, 1)]), (⟨5, by omega⟩, [(45, 1), (58, 1), (50, 1), (56, 1), (60, 1), (61, 1), (46, 2), (64, 1), (37, 1), (52, 1), (27, 1)]), (⟨6, by omega⟩, [(65, 1), (67, 1), (50, 1), (49, 1), (58, 1), (15, 1), (57, 1), (16, 1)]), (⟨7, by omega⟩, [(26, 2), (15, 2), (37, 2), (31, 2), (40, 2), (23, 2), (30, 2), (22, 2), (27, 2), (25, 2), (16, 2), (20, 2)]), (⟨8, by omega⟩, [(78, 2), (82, 6), (87, 1), (91, 1), (81, 1), (73, 2), (80, 1), (74, 2), (79, 1), (94, 1), (90, 1), (84, 1)]), (⟨9, by omega⟩, [(73, 2), (82, 6), (80, 1), (91, 1), (81, 1), (84, 1), (78, 2), (74, 2), (90, 1), (87, 1), (79, 1), (94, 1)]), (⟨10, by omega⟩, [(8, 4), (12, 4), (9, 4), (11, 4), (10, 4)]), (⟨11, by omega⟩, [(46, 4), (50, 2), (64, 2), (27, 2), (58, 2), (37, 2), (60, 2), (56, 2), (52, 2), (45, 2), (61, 2)]), (⟨12, by omega⟩, [(87, 1), (91, 1), (74, 2), (94, 1), (84, 1), (82, 6), (78, 2), (79, 1), (73, 2), (80, 1), (90, 1), (81, 1)]), (⟨13, by omega⟩, [(79, 1), (74, 2), (73, 2), (81, 1), (87, 1), (84, 1), (82, 6), (94, 1), (90, 1), (78, 2), (91, 1), (80, 1)]), (⟨14, by omega⟩, [(57, 3), (65, 3), (49, 3), (67, 3), (50, 3), (58, 3), (16, 3), (15, 3)]), (⟨15, by omega⟩, [(45, 1), (75, 1), (26, 1)]), (⟨16, by omega⟩, [(61, 1), (64, 1), (58, 1), (45, 1), (46, 2), (56, 1), (60, 1), (52, 1), (37, 1), (50, 1), (27, 1)]), (⟨17, by omega⟩, [(88, 1), (74, 1), (73, 1), (93, 2), (87, 1), (81, 1), (77, 1), (78, 1)]), (⟨18, by omega⟩, [(93, 2), (73, 1), (78, 1), (81, 1), (88, 1), (77, 1), (87, 1), (74, 1)]), (⟨19, by omega⟩, [(43, 3), (8, 3), (11, 3)]), (⟨20, by omega⟩, [(26, 4), (45, 4), (75, 4)]), (⟨21, by omega⟩, [(74, 1), (93, 2), (78, 1), (87, 1), (88, 1), (77, 1), (81, 1), (73, 1)]), (⟨22, by omega⟩, [(49, 1), (15, 1), (67, 1), (65, 1), (58, 1), (57, 1), (50, 1), (16, 1)]), (⟨23, by omega⟩, [(79, 1), (86, 1), (88, 1), (84, 1), (76, 1), (91, 1)]), (⟨24, by omega⟩, [(76, 1), (88, 1), (86, 1), (91, 1), (79, 1), (84, 1)]), (⟨25, by omega⟩, [(8, 2), (43, 2), (11, 2)]), (⟨26, by omega⟩, [(10, 1), (11, 1), (8, 1), (12, 1), (9, 1)]), (⟨27, by omega⟩, [(78, 1), (77, 1), (76, 1), (74, 1), (73, 1)]), (⟨28, by omega⟩, [(74, 2), (73, 2), (90, 1), (82, 6), (84, 1), (81, 1), (78, 2), (91, 1), (87, 1), (79, 1), (94, 1), (80, 1)]), (⟨29, by omega⟩, [(89, 2), (83, 2), (23, 1), (61, 1), (56, 1), (85, 2), (60, 1), (92, 1), (30, 1), (65, 1), (75, 1), (40, 1), (95, 1), (49, 1), (57, 1), (31, 1), (52, 1), (22, 1), (67, 1), (25, 1)]), (⟨30, by omega⟩, [(95, 1), (83, 2), (22, 1), (56, 1), (60, 1), (85, 2), (75, 1), (92, 1), (67, 1), (30, 1), (89, 2), (52, 1), (65, 1), (57, 1), (25, 1), (40, 1), (61, 1), (49, 1), (31, 1), (23, 1)]), (⟨31, by omega⟩, [(71, 5), (72, 3), (3, 1)]), (⟨32, by omega⟩, [(78, 2), (73, 2), (74, 2), (81, 2), (93, 4), (77, 2), (88, 2), (87, 2)]), (⟨33, by omega⟩, [(61, 1), (85, 2), (95, 1), (89, 2), (52, 1), (25, 1), (67, 1), (75, 1), (40, 1), (83, 2), (60, 1), (56, 1), (92, 1), (65, 1), (31, 1), (22, 1), (49, 1), (57, 1), (30, 1), (23, 1)]), (⟨34, by omega⟩, [(49, 1), (89, 2), (83, 2), (60, 1), (75, 1), (85, 2), (30, 1), (52, 1), (57, 1), (25, 1), (31, 1), (92, 1), (67, 1), (61, 1), (23, 1), (95, 1), (65, 1), (56, 1), (40, 1), (22, 1)]), (⟨35, by omega⟩, [(73, 4), (77, 4), (76, 4), (74, 4), (78, 4)]), (⟨36, by omega⟩, [(76, 3), (88, 3), (86, 3), (79, 3), (91, 3), (84, 3)]), (⟨37, by omega⟩, [(83, 2), (75, 1), (89, 2), (57, 1), (85, 2), (52, 1), (92, 1), (65, 1), (49, 1), (95, 1), (22, 1), (61, 1), (56, 1), (40, 1), (31, 1), (67, 1), (23, 1), (60, 1), (30, 1), (25, 1)])]
set_option maxHeartbeats 15000000 in theorem b1_comp_31 : ((m1S4RowOrbs ⟨31, by omega⟩).map fun (b, os) => (b, compressOrbs os)) = b1_clit_31 := by decide
set_option maxHeartbeats 15000000 in theorem b1_chk_31 : checkM1S4RowComp ⟨31, by omega⟩ b1_clit_31 = true := by decide
theorem b1_row_31 : checkM1S4Row ⟨31, by omega⟩ = true := by unfold checkM1S4Row; rw [b1_comp_31]; exact b1_chk_31

end GodelAscension.Cayley_AC_6_3_BlocksS4_S31
