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

namespace GodelAscension.Cayley_AC_6_3_BlocksF20_S13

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

def b0_clit_26 : List (Fin 37 × List (Nat × Nat)) := [(⟨0, by omega⟩, [(5, 1)]), (⟨1, by omega⟩, [(36, 1), (24, 4), (29, 4), (35, 2), (19, 2), (39, 1), (28, 1), (33, 1), (21, 4)]), (⟨2, by omega⟩, [(24, 2), (21, 4), (39, 1), (19, 3), (42, 2), (35, 1), (28, 2), (29, 2), (36, 2), (33, 1)]), (⟨3, by omega⟩, [(33, 2), (42, 2), (21, 4), (28, 1), (24, 2), (29, 2), (35, 1), (19, 3), (36, 1), (39, 2)]), (⟨4, by omega⟩, [(59, 1), (68, 1), (36, 3), (48, 3), (55, 2), (33, 3), (63, 2), (53, 1), (69, 2), (29, 1), (70, 1)]), (⟨5, by omega⟩, [(69, 2), (33, 3), (55, 1), (53, 2), (59, 2), (36, 3), (63, 1), (70, 1), (48, 3), (29, 1), (68, 1)]), (⟨6, by omega⟩, [(53, 3), (68, 2), (47, 2), (59, 3), (55, 1), (70, 2), (63, 1), (13, 2), (19, 2)]), (⟨7, by omega⟩, [(36, 3), (39, 3), (28, 3), (35, 2), (13, 2), (14, 1), (33, 3), (21, 2)]), (⟨8, by omega⟩, [(77, 3), (81, 1), (93, 2), (78, 3), (76, 1), (74, 1), (73, 1), (88, 2), (87, 1)]), (⟨9, by omega⟩, [(77, 3), (74, 3), (88, 2), (78, 1), (73, 2), (81, 2), (93, 2)]), (⟨10, by omega⟩, [(21, 1), (35, 1), (28, 1), (13, 1), (36, 1)]), (⟨11, by omega⟩, [(93, 3), (76, 1), (87, 1), (81, 2), (78, 3), (73, 3), (88, 1), (74, 1), (77, 1)]), (⟨12, by omega⟩, [(87, 2), (78, 1), (73, 2), (81, 2), (93, 4), (74, 2), (77, 1), (76, 1)]), (⟨13, by omega⟩, [(70, 2), (55, 3), (19, 2), (63, 3), (59, 1), (68, 2), (53, 1), (13, 2), (47, 2)]), (⟨14, by omega⟩, [(33, 1), (35, 1), (13, 1), (21, 1), (39, 1)]), (⟨15, by omega⟩, [(81, 1), (93, 3), (73, 1), (77, 1), (87, 2), (78, 3), (76, 1), (74, 3), (88, 1)]), (⟨16, by omega⟩, [(88, 2), (74, 2), (93, 2), (73, 3), (77, 3), (87, 2), (78, 1)]), (⟨17, by omega⟩, [(48, 6), (29, 2), (70, 2), (63, 1), (68, 2), (59, 1), (36, 2), (33, 2), (53, 1), (55, 1)]), (⟨18, by omega⟩, [(98, 2), (68, 6), (14, 1)]), (⟨19, by omega⟩, [(47, 4), (69, 4), (19, 4), (29, 4), (48, 4)]), (⟨20, by omega⟩, [(93, 2), (77, 8), (101, 2), (103, 1), (99, 1)]), (⟨21, by omega⟩, [(77, 4), (103, 1), (99, 2), (104, 2), (93, 3), (101, 1)]), (⟨22, by omega⟩, [(104, 2), (93, 3), (99, 1), (77, 4), (103, 2), (101, 1)]), (⟨23, by omega⟩, [(68, 2), (98, 2)]), (⟨24, by omega⟩, [(101, 4), (104, 3), (88, 2), (76, 4)]), (⟨25, by omega⟩, [(88, 6), (76, 4), (101, 4), (104, 1)]), (⟨26, by omega⟩, [(93, 6), (101, 2), (99, 3), (103, 3), (5, 1)]), (⟨27, by omega⟩, [(77, 1), (76, 1), (78, 1)]), (⟨28, by omega⟩, [(102, 4), (63, 1), (24, 2), (69, 2), (98, 1), (47, 2), (105, 1), (100, 1), (53, 1), (35, 2), (42, 1)]), (⟨29, by omega⟩, [(74, 4), (76, 3), (78, 3), (73, 4), (77, 3)]), (⟨30, by omega⟩, [(53, 2), (105, 2), (98, 1), (102, 2), (100, 2), (39, 2), (69, 2), (28, 2), (63, 2), (42, 1)]), (⟨31, by omega⟩, [(24, 2), (102, 4), (47, 1), (70, 2), (63, 2), (100, 2), (39, 2), (69, 1), (28, 2), (35, 1)]), (⟨32, by omega⟩, [(105, 2), (39, 2), (102, 4), (24, 2), (53, 2), (28, 2), (69, 1), (35, 1), (47, 1), (70, 2)]), (⟨33, by omega⟩, [(93, 1), (101, 1), (99, 1)]), (⟨34, by omega⟩, [(63, 2), (42, 1), (35, 2), (100, 2), (53, 1), (24, 1), (70, 2), (47, 2), (98, 1), (102, 1), (69, 1), (105, 1), (39, 1), (28, 1)]), (⟨35, by omega⟩, [(70, 2), (100, 1), (53, 2), (28, 1), (105, 2), (42, 1), (35, 2), (98, 1), (102, 1), (69, 1), (47, 2), (39, 1), (24, 1), (63, 1)]), (⟨36, by omega⟩, [(103, 1), (93, 1), (101, 1)])]
set_option maxHeartbeats 15000000 in theorem b0_comp_26 : ((m1F20RowOrbs ⟨26, by omega⟩).map fun (b, os) => (b, compressOrbs os)) = b0_clit_26 := by decide
set_option maxHeartbeats 15000000 in theorem b0_chk_26 : checkM1F20RowComp ⟨26, by omega⟩ b0_clit_26 = true := by decide
theorem b0_row_26 : checkM1F20Row ⟨26, by omega⟩ = true := by unfold checkM1F20Row; rw [b0_comp_26]; exact b0_chk_26
def b0_clit_27 : List (Fin 37 × List (Nat × Nat)) := [(⟨0, by omega⟩, [(3, 1)]), (⟨1, by omega⟩, [(26, 5), (20, 5), (30, 5), (23, 5)]), (⟨2, by omega⟩, [(16, 5), (37, 5), (31, 5), (22, 5)]), (⟨3, by omega⟩, [(15, 5), (27, 5), (25, 5), (40, 5)]), (⟨4, by omega⟩, [(60, 5), (56, 5), (27, 5), (58, 5)]), (⟨5, by omega⟩, [(61, 5), (37, 5), (52, 5), (50, 5)]), (⟨6, by omega⟩, [(67, 5), (50, 5), (49, 5), (16, 5)]), (⟨7, by omega⟩, [(8, 5), (11, 5), (10, 5)]), (⟨8, by omega⟩, [(78, 10), (84, 5)]), (⟨9, by omega⟩, [(74, 5), (82, 5), (81, 5)]), (⟨10, by omega⟩, [(9, 5)]), (⟨11, by omega⟩, [(82, 10), (73, 5), (80, 5)]), (⟨12, by omega⟩, [(90, 5), (79, 5), (91, 5)]), (⟨13, by omega⟩, [(65, 5), (58, 5), (15, 5), (57, 5)]), (⟨14, by omega⟩, [(12, 5)]), (⟨15, by omega⟩, [(74, 5), (82, 10), (94, 5)]), (⟨16, by omega⟩, [(82, 5), (87, 5), (73, 5)]), (⟨17, by omega⟩, [(46, 10), (64, 5), (45, 5)]), (⟨18, by omega⟩, [(75, 5), (26, 5)]), (⟨19, by omega⟩, [(8, 5), (43, 5), (11, 5)]), (⟨20, by omega⟩, [(77, 5), (88, 5), (78, 5)]), (⟨21, by omega⟩, [(81, 5), (93, 5), (73, 5)]), (⟨22, by omega⟩, [(87, 5), (74, 5), (93, 5)]), (⟨23, by omega⟩, [(45, 5)]), (⟨24, by omega⟩, [(88, 5), (84, 5), (76, 5)]), (⟨25, by omega⟩, [(86, 5), (79, 5), (91, 5)]), (⟨26, by omega⟩, [(78, 5), (77, 5), (76, 5)]), (⟨27, by omega⟩, [(72, 3), (3, 1)]), (⟨28, by omega⟩, [(92, 5), (85, 10)]), (⟨29, by omega⟩, [(71, 5)]), (⟨30, by omega⟩, [(30, 5), (75, 5), (23, 5), (95, 5)]), (⟨31, by omega⟩, [(67, 5), (52, 5), (83, 5), (22, 5)]), (⟨32, by omega⟩, [(25, 5), (89, 5), (65, 5), (60, 5)]), (⟨33, by omega⟩, [(73, 5)]), (⟨34, by omega⟩, [(31, 5), (49, 5), (61, 5), (83, 5)]), (⟨35, by omega⟩, [(89, 5), (57, 5), (40, 5), (56, 5)]), (⟨36, by omega⟩, [(74, 5)])]
set_option maxHeartbeats 15000000 in theorem b0_comp_27 : ((m1F20RowOrbs ⟨27, by omega⟩).map fun (b, os) => (b, compressOrbs os)) = b0_clit_27 := by decide
set_option maxHeartbeats 15000000 in theorem b0_chk_27 : checkM1F20RowComp ⟨27, by omega⟩ b0_clit_27 = true := by decide
theorem b0_row_27 : checkM1F20Row ⟨27, by omega⟩ = true := by unfold checkM1F20Row; rw [b0_comp_27]; exact b0_chk_27

end GodelAscension.Cayley_AC_6_3_BlocksF20_S13
