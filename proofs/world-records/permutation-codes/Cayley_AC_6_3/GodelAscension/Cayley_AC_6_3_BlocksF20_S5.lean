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

namespace GodelAscension.Cayley_AC_6_3_BlocksF20_S5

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

def b0_clit_10 : List (Fin 37 × List (Nat × Nat)) := [(⟨0, by omega⟩, [(1, 1)]), (⟨1, by omega⟩, [(17, 4), (20, 4), (41, 4), (9, 4)]), (⟨2, by omega⟩, [(21, 8), (17, 4), (12, 4)]), (⟨3, by omega⟩, [(20, 4), (21, 8), (10, 4)]), (⟨4, by omega⟩, [(19, 4), (37, 4), (15, 4), (29, 4)]), (⟨5, by omega⟩, [(15, 4), (33, 4), (32, 4), (19, 4)]), (⟨6, by omega⟩, [(13, 4), (27, 4), (33, 4), (32, 4)]), (⟨7, by omega⟩, [(9, 4), (10, 4)]), (⟨8, by omega⟩, [(22, 4), (16, 4), (37, 4), (31, 4), (9, 4)]), (⟨9, by omega⟩, [(23, 4), (22, 4), (27, 8), (10, 4)]), (⟨10, by omega⟩, [(12, 4), (1, 1)]), (⟨11, by omega⟩, [(25, 8), (31, 4), (30, 4)]), (⟨12, by omega⟩, [(20, 4), (30, 4), (23, 4), (26, 4), (12, 4)]), (⟨13, by omega⟩, [(37, 4), (36, 4), (29, 4), (8, 4)]), (⟨14, by omega⟩, []), (⟨15, by omega⟩, [(15, 8), (26, 4), (37, 4), (11, 4)]), (⟨16, by omega⟩, [(16, 4), (20, 4), (40, 8), (8, 4)]), (⟨17, by omega⟩, [(16, 8), (27, 4), (36, 4), (11, 4)]), (⟨18, by omega⟩, [(38, 4), (26, 4)]), (⟨19, by omega⟩, [(8, 4), (11, 4)]), (⟨20, by omega⟩, [(19, 4), (28, 4), (36, 4), (21, 4), (42, 4)]), (⟨21, by omega⟩, [(24, 4), (39, 4), (19, 4), (21, 4), (29, 4)]), (⟨22, by omega⟩, [(21, 4), (24, 4), (33, 4), (35, 4), (29, 4)]), (⟨23, by omega⟩, [(14, 1), (26, 4)]), (⟨24, by omega⟩, [(17, 4), (32, 8), (18, 4), (34, 4)]), (⟨25, by omega⟩, [(18, 4), (38, 4), (41, 4), (17, 4), (34, 4)]), (⟨26, by omega⟩, [(13, 4), (36, 4), (28, 4), (21, 4), (35, 4)]), (⟨27, by omega⟩, [(9, 4)]), (⟨28, by omega⟩, [(22, 8), (40, 4), (30, 4), (28, 4)]), (⟨29, by omega⟩, [(11, 4), (8, 4), (10, 4), (12, 4)]), (⟨30, by omega⟩, [(23, 4), (18, 4), (34, 4), (30, 4)]), (⟨31, by omega⟩, [(18, 4), (42, 4), (40, 4), (39, 4)]), (⟨32, by omega⟩, [(24, 4), (28, 4), (23, 4), (31, 4)]), (⟨33, by omega⟩, [(39, 4)]), (⟨34, by omega⟩, [(25, 4), (35, 4), (34, 4), (39, 4)]), (⟨35, by omega⟩, [(25, 4), (35, 4), (24, 4), (31, 4)]), (⟨36, by omega⟩, [(14, 1), (33, 4)])]
set_option maxHeartbeats 15000000 in theorem b0_comp_10 : ((m1F20RowOrbs ⟨10, by omega⟩).map fun (b, os) => (b, compressOrbs os)) = b0_clit_10 := by decide
set_option maxHeartbeats 15000000 in theorem b0_chk_10 : checkM1F20RowComp ⟨10, by omega⟩ b0_clit_10 = true := by decide
theorem b0_row_10 : checkM1F20Row ⟨10, by omega⟩ = true := by unfold checkM1F20Row; rw [b0_comp_10]; exact b0_chk_10
def b0_clit_11 : List (Fin 37 × List (Nat × Nat)) := [(⟨0, by omega⟩, [(3, 1)]), (⟨1, by omega⟩, [(22, 2), (15, 2), (23, 1), (40, 2), (37, 2), (31, 1), (27, 1), (20, 1), (10, 2), (9, 1), (8, 2), (11, 1), (12, 1)]), (⟨2, by omega⟩, [(26, 1), (30, 2), (37, 1), (31, 2), (25, 2), (20, 1), (16, 1), (22, 1), (23, 1), (10, 1), (12, 2), (8, 1), (9, 1), (11, 1)]), (⟨3, by omega⟩, [(27, 2), (16, 2), (25, 1), (20, 1), (30, 1), (15, 1), (26, 2), (23, 1), (40, 1), (10, 1), (11, 2), (8, 1), (9, 2), (12, 1)]), (⟨4, by omega⟩, [(46, 1), (56, 2), (45, 1), (60, 1), (50, 3), (27, 1), (58, 1), (16, 2), (67, 1), (64, 1), (65, 1), (57, 1), (43, 1), (8, 2)]), (⟨5, by omega⟩, [(46, 2), (50, 2), (27, 1), (52, 2), (65, 2), (67, 1), (45, 1), (57, 2), (58, 1), (61, 1), (16, 1), (11, 1), (8, 1)]), (⟨6, by omega⟩, [(57, 1), (67, 1), (49, 1), (65, 1), (52, 2), (58, 2), (46, 3), (61, 1), (27, 2), (60, 1), (45, 1), (11, 2)]), (⟨7, by omega⟩, [(40, 2), (26, 1), (27, 1), (23, 2), (37, 2), (20, 2), (22, 2), (30, 1), (15, 2), (31, 1), (9, 1), (8, 1), (12, 1), (10, 1)]), (⟨8, by omega⟩, [(73, 2), (91, 1), (78, 2), (80, 2), (79, 1), (82, 4), (84, 1), (90, 1), (71, 1)]), (⟨9, by omega⟩, [(73, 3), (81, 2), (82, 4), (84, 1), (94, 1), (79, 2), (72, 1)]), (⟨10, by omega⟩, [(31, 1), (30, 1), (25, 2)]), (⟨11, by omega⟩, [(74, 2), (79, 1), (87, 3), (82, 4), (94, 2), (91, 2), (78, 2), (3, 1)]), (⟨12, by omega⟩, [(82, 4), (94, 1), (87, 1), (74, 2), (78, 2), (84, 1), (81, 1), (73, 1), (71, 1)]), (⟨13, by omega⟩, [(58, 1), (16, 1), (15, 1), (50, 3), (60, 1), (45, 1), (61, 1), (56, 2), (64, 2), (46, 1), (37, 2), (43, 2), (8, 2)]), (⟨14, by omega⟩, [(16, 2), (27, 1), (26, 1), (11, 1)]), (⟨15, by omega⟩, [(78, 2), (82, 4), (73, 2), (90, 1), (74, 2), (71, 1), (72, 1)]), (⟨16, by omega⟩, [(82, 4), (74, 2), (90, 2), (80, 2), (91, 1), (81, 1), (84, 1), (72, 1), (71, 2)]), (⟨17, by omega⟩, [(58, 3), (37, 2), (61, 1), (64, 1), (15, 3), (49, 3), (67, 1), (60, 1), (46, 1), (43, 2), (11, 2)]), (⟨18, by omega⟩, [(26, 3), (45, 4), (75, 3)]), (⟨19, by omega⟩, [(57, 1), (50, 2), (16, 1), (64, 1), (56, 1), (49, 1), (60, 1), (15, 1), (46, 2), (37, 1), (61, 1), (27, 1), (65, 1), (45, 1), (52, 1), (58, 2), (67, 1)]), (⟨20, by omega⟩, [(73, 3), (78, 3), (93, 3), (74, 1), (81, 2), (76, 2), (87, 1), (77, 1)]), (⟨21, by omega⟩, [(77, 2), (88, 2), (81, 1), (93, 2), (76, 1), (74, 4), (78, 2), (73, 2)]), (⟨22, by omega⟩, [(74, 2), (87, 2), (88, 1), (78, 2), (77, 4), (73, 2), (93, 1), (76, 1)]), (⟨23, by omega⟩, [(75, 2), (45, 1), (26, 2)]), (⟨24, by omega⟩, [(91, 3), (84, 2), (86, 3), (79, 3), (76, 2), (88, 2)]), (⟨25, by omega⟩, [(79, 2), (76, 3), (88, 3), (86, 2), (84, 3), (91, 2)]), (⟨26, by omega⟩, [(73, 3), (76, 1), (74, 1), (78, 3), (77, 1), (93, 3), (87, 1), (81, 2), (88, 1)]), (⟨27, by omega⟩, [(73, 1), (80, 1), (82, 2)]), (⟨28, by omega⟩, [(22, 3), (56, 1), (65, 1), (95, 2), (83, 3), (85, 1), (60, 3), (49, 1), (40, 2), (30, 2), (92, 1)]), (⟨29, by omega⟩, [(84, 1), (74, 2), (90, 1), (82, 4), (79, 1), (81, 1), (87, 1), (78, 2), (73, 1), (94, 1), (91, 1)]), (⟨30, by omega⟩, [(67, 1), (85, 2), (61, 1), (40, 1), (65, 1), (89, 2), (60, 1), (25, 1), (57, 1), (22, 1), (31, 1), (92, 1), (83, 2), (49, 1), (56, 1), (52, 1)]), (⟨31, by omega⟩, [(83, 1), (49, 1), (89, 3), (92, 2), (95, 2), (23, 2), (40, 2), (61, 2), (56, 1), (25, 1), (85, 1), (22, 1)]), (⟨32, by omega⟩, [(75, 2), (85, 3), (83, 2), (60, 1), (56, 1), (57, 2), (30, 2), (65, 1), (52, 1), (31, 2), (67, 1), (49, 1)]), (⟨33, by omega⟩, [(93, 1), (88, 1), (74, 2)]), (⟨34, by omega⟩, [(23, 2), (25, 2), (31, 1), (61, 2), (92, 1), (52, 1), (49, 1), (89, 3), (67, 1), (83, 1), (95, 1), (85, 1), (65, 1), (75, 1)]), (⟨35, by omega⟩, [(89, 2), (57, 2), (30, 1), (52, 2), (67, 2), (85, 2), (31, 1), (75, 2), (25, 1), (23, 1), (56, 1), (65, 1), (83, 1)]), (⟨36, by omega⟩, [(77, 2), (87, 1)])]
set_option maxHeartbeats 15000000 in theorem b0_comp_11 : ((m1F20RowOrbs ⟨11, by omega⟩).map fun (b, os) => (b, compressOrbs os)) = b0_clit_11 := by decide
set_option maxHeartbeats 15000000 in theorem b0_chk_11 : checkM1F20RowComp ⟨11, by omega⟩ b0_clit_11 = true := by decide
theorem b0_row_11 : checkM1F20Row ⟨11, by omega⟩ = true := by unfold checkM1F20Row; rw [b0_comp_11]; exact b0_chk_11

end GodelAscension.Cayley_AC_6_3_BlocksF20_S5
