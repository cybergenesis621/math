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

namespace GodelAscension.Cayley_AC_6_3_BlocksF20_S7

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

def b0_clit_14 : List (Fin 37 × List (Nat × Nat)) := [(⟨0, by omega⟩, [(1, 1)]), (⟨1, by omega⟩, [(20, 4), (17, 4), (41, 4), (12, 4)]), (⟨2, by omega⟩, [(21, 8), (20, 4), (10, 4)]), (⟨3, by omega⟩, [(17, 4), (21, 8), (9, 4)]), (⟨4, by omega⟩, [(19, 4), (36, 4), (16, 4), (32, 4)]), (⟨5, by omega⟩, [(16, 4), (27, 4), (29, 4), (19, 4)]), (⟨6, by omega⟩, [(33, 4), (27, 4), (29, 4), (8, 4)]), (⟨7, by omega⟩, [(12, 4), (10, 4)]), (⟨8, by omega⟩, [(15, 4), (25, 4), (40, 4), (27, 4), (12, 4)]), (⟨9, by omega⟩, [(20, 4), (15, 4), (31, 8), (8, 4)]), (⟨10, by omega⟩, []), (⟨11, by omega⟩, [(16, 8), (27, 4), (26, 4), (11, 4)]), (⟨12, by omega⟩, [(23, 4), (26, 4), (20, 4), (30, 4), (9, 4)]), (⟨13, by omega⟩, [(13, 4), (36, 4), (37, 4), (32, 4)]), (⟨14, by omega⟩, [(9, 4), (1, 1)]), (⟨15, by omega⟩, [(22, 8), (30, 4), (40, 4)]), (⟨16, by omega⟩, [(25, 4), (23, 4), (37, 8), (10, 4)]), (⟨17, by omega⟩, [(15, 8), (33, 4), (37, 4), (11, 4)]), (⟨18, by omega⟩, [(38, 4), (26, 4)]), (⟨19, by omega⟩, [(8, 4), (11, 4)]), (⟨20, by omega⟩, [(21, 4), (33, 4), (39, 4), (19, 4), (42, 4)]), (⟨21, by omega⟩, [(24, 4), (36, 4), (21, 4), (35, 4), (29, 4)]), (⟨22, by omega⟩, [(19, 4), (24, 4), (28, 4), (21, 4), (29, 4)]), (⟨23, by omega⟩, [(14, 1), (26, 4)]), (⟨24, by omega⟩, [(18, 4), (32, 8), (17, 4), (34, 4)]), (⟨25, by omega⟩, [(17, 4), (41, 4), (38, 4), (18, 4), (34, 4)]), (⟨26, by omega⟩, [(13, 4), (39, 4), (33, 4), (35, 4), (21, 4)]), (⟨27, by omega⟩, [(12, 4)]), (⟨28, by omega⟩, [(25, 8), (39, 4), (30, 4), (31, 4)]), (⟨29, by omega⟩, [(10, 4), (8, 4), (11, 4), (9, 4)]), (⟨30, by omega⟩, [(18, 4), (34, 4), (23, 4), (30, 4)]), (⟨31, by omega⟩, [(23, 4), (24, 4), (39, 4), (40, 4)]), (⟨32, by omega⟩, [(31, 4), (18, 4), (42, 4), (28, 4)]), (⟨33, by omega⟩, [(14, 1), (36, 4)]), (⟨34, by omega⟩, [(24, 4), (22, 4), (35, 4), (40, 4)]), (⟨35, by omega⟩, [(22, 4), (35, 4), (28, 4), (34, 4)]), (⟨36, by omega⟩, [(28, 4)])]
set_option maxHeartbeats 15000000 in theorem b0_comp_14 : ((m1F20RowOrbs ⟨14, by omega⟩).map fun (b, os) => (b, compressOrbs os)) = b0_clit_14 := by decide
set_option maxHeartbeats 15000000 in theorem b0_chk_14 : checkM1F20RowComp ⟨14, by omega⟩ b0_clit_14 = true := by decide
theorem b0_row_14 : checkM1F20Row ⟨14, by omega⟩ = true := by unfold checkM1F20Row; rw [b0_comp_14]; exact b0_chk_14
def b0_clit_15 : List (Fin 37 × List (Nat × Nat)) := [(⟨0, by omega⟩, [(3, 1)]), (⟨1, by omega⟩, [(27, 2), (16, 2), (25, 2), (20, 1), (37, 1), (31, 2), (40, 1), (23, 1), (10, 2), (8, 2), (12, 1), (9, 1), (11, 1)]), (⟨2, by omega⟩, [(26, 2), (37, 2), (30, 1), (31, 1), (22, 1), (15, 2), (20, 1), (23, 1), (16, 1), (10, 1), (11, 2), (12, 2), (9, 1), (8, 1)]), (⟨3, by omega⟩, [(22, 2), (15, 1), (23, 1), (40, 2), (30, 2), (20, 1), (26, 1), (25, 1), (27, 1), (9, 2), (12, 1), (8, 1), (11, 1), (10, 1)]), (⟨4, by omega⟩, [(56, 1), (46, 2), (45, 1), (60, 2), (49, 2), (37, 1), (67, 2), (58, 2), (15, 1), (65, 1), (50, 1), (8, 1), (11, 1)]), (⟨5, by omega⟩, [(37, 1), (58, 3), (61, 2), (64, 1), (15, 2), (46, 1), (67, 1), (52, 1), (49, 1), (45, 1), (50, 1), (65, 1), (43, 1), (8, 2)]), (⟨6, by omega⟩, [(58, 3), (16, 1), (15, 1), (50, 1), (52, 1), (61, 2), (46, 1), (56, 1), (64, 2), (27, 2), (45, 1), (43, 2), (8, 2)]), (⟨7, by omega⟩, [(16, 2), (31, 2), (23, 2), (27, 2), (25, 2), (37, 1), (20, 2), (40, 1), (30, 1), (26, 1), (8, 1), (9, 1), (10, 1), (12, 1)]), (⟨8, by omega⟩, [(78, 2), (82, 4), (91, 1), (74, 2), (94, 2), (79, 1), (90, 1), (84, 1), (71, 1)]), (⟨9, by omega⟩, [(82, 4), (94, 2), (91, 1), (90, 2), (73, 2), (84, 1), (87, 1), (72, 1), (71, 2)]), (⟨10, by omega⟩, [(26, 1), (15, 2), (37, 1), (11, 1)]), (⟨11, by omega⟩, [(82, 4), (74, 2), (90, 1), (73, 2), (78, 2), (72, 1), (71, 1)]), (⟨12, by omega⟩, [(73, 2), (81, 1), (82, 4), (84, 1), (78, 2), (80, 1), (74, 1), (87, 1), (71, 1)]), (⟨13, by omega⟩, [(57, 1), (67, 1), (49, 1), (65, 1), (45, 1), (60, 2), (46, 3), (37, 2), (50, 2), (52, 1), (56, 1), (11, 2)]), (⟨14, by omega⟩, [(40, 1), (30, 1), (22, 2)]), (⟨15, by omega⟩, [(73, 2), (91, 2), (78, 2), (80, 2), (82, 4), (81, 3), (79, 1), (3, 1)]), (⟨16, by omega⟩, [(74, 3), (79, 2), (87, 2), (82, 4), (84, 1), (80, 1), (72, 1)]), (⟨17, by omega⟩, [(50, 3), (46, 1), (27, 2), (52, 1), (65, 1), (16, 3), (57, 3), (64, 1), (56, 1), (43, 2), (11, 2)]), (⟨18, by omega⟩, [(45, 4), (26, 3), (75, 3)]), (⟨19, by omega⟩, [(16, 1), (64, 1), (57, 1), (50, 2), (56, 1), (61, 1), (65, 1), (27, 1), (45, 1), (60, 1), (49, 1), (46, 2), (15, 1), (37, 1), (52, 1), (58, 2), (67, 1)]), (⟨20, by omega⟩, [(87, 2), (74, 3), (78, 3), (76, 2), (81, 1), (93, 3), (73, 1), (77, 1)]), (⟨21, by omega⟩, [(77, 4), (81, 2), (88, 1), (93, 1), (74, 2), (73, 2), (78, 2), (76, 1)]), (⟨22, by omega⟩, [(78, 2), (73, 4), (93, 2), (88, 2), (74, 2), (77, 2), (76, 1), (87, 1)]), (⟨23, by omega⟩, [(75, 2), (26, 2), (45, 1)]), (⟨24, by omega⟩, [(79, 3), (88, 2), (76, 2), (86, 3), (84, 2), (91, 3)]), (⟨25, by omega⟩, [(91, 2), (84, 3), (76, 3), (79, 2), (88, 3), (86, 2)]), (⟨26, by omega⟩, [(76, 1), (73, 1), (78, 3), (74, 3), (93, 3), (87, 2), (81, 1), (88, 1), (77, 1)]), (⟨27, by omega⟩, [(82, 2), (74, 1), (94, 1)]), (⟨28, by omega⟩, [(89, 3), (30, 2), (57, 1), (52, 3), (61, 1), (25, 3), (95, 2), (85, 1), (92, 1), (67, 1), (31, 2)]), (⟨29, by omega⟩, [(90, 1), (74, 1), (84, 1), (73, 2), (82, 4), (87, 1), (78, 2), (79, 1), (80, 1), (81, 1), (91, 1)]), (⟨30, by omega⟩, [(49, 1), (83, 2), (89, 2), (92, 1), (52, 1), (56, 1), (31, 1), (85, 2), (22, 1), (57, 1), (65, 1), (60, 1), (25, 1), (67, 1), (40, 1), (61, 1)]), (⟨31, by omega⟩, [(85, 3), (67, 1), (61, 1), (40, 2), (57, 1), (49, 2), (30, 2), (52, 1), (65, 1), (75, 2), (89, 2), (60, 1)]), (⟨32, by omega⟩, [(25, 1), (23, 2), (31, 2), (89, 1), (95, 2), (22, 1), (92, 2), (61, 1), (56, 2), (83, 3), (57, 1), (85, 1)]), (⟨33, by omega⟩, [(77, 2), (81, 1)]), (⟨34, by omega⟩, [(75, 2), (83, 2), (85, 2), (60, 2), (67, 1), (65, 2), (40, 1), (23, 1), (49, 2), (22, 1), (61, 1), (89, 1), (30, 1)]), (⟨35, by omega⟩, [(22, 2), (65, 1), (56, 2), (95, 1), (92, 1), (23, 2), (75, 1), (60, 1), (40, 1), (89, 1), (83, 3), (67, 1), (85, 1), (57, 1)]), (⟨36, by omega⟩, [(93, 1), (88, 1), (73, 2)])]
set_option maxHeartbeats 15000000 in theorem b0_comp_15 : ((m1F20RowOrbs ⟨15, by omega⟩).map fun (b, os) => (b, compressOrbs os)) = b0_clit_15 := by decide
set_option maxHeartbeats 15000000 in theorem b0_chk_15 : checkM1F20RowComp ⟨15, by omega⟩ b0_clit_15 = true := by decide
theorem b0_row_15 : checkM1F20Row ⟨15, by omega⟩ = true := by unfold checkM1F20Row; rw [b0_comp_15]; exact b0_chk_15

end GodelAscension.Cayley_AC_6_3_BlocksF20_S7
