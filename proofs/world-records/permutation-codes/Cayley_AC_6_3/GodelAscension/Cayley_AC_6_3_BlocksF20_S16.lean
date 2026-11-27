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

namespace GodelAscension.Cayley_AC_6_3_BlocksF20_S16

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

def b0_clit_32 : List (Fin 37 × List (Nat × Nat)) := [(⟨0, by omega⟩, [(7, 1)]), (⟨1, by omega⟩, [(40, 3), (18, 2), (31, 1), (24, 2), (23, 2), (42, 2), (39, 3), (28, 1)]), (⟨2, by omega⟩, [(35, 2), (30, 2), (40, 1), (25, 2), (24, 2), (34, 1), (18, 1), (22, 2), (31, 2), (28, 1), (23, 1)]), (⟨3, by omega⟩, [(23, 1), (39, 1), (28, 2), (35, 2), (34, 3), (30, 2), (22, 2), (25, 2), (31, 1), (18, 1)]), (⟨4, by omega⟩, [(61, 1), (63, 1), (56, 1), (53, 1), (65, 2), (60, 1), (67, 1), (54, 1), (57, 2), (52, 2), (69, 1), (70, 1), (49, 1)]), (⟨5, by omega⟩, [(54, 2), (52, 1), (65, 1), (47, 2), (62, 1), (53, 1), (63, 1), (61, 1), (70, 1), (56, 1), (57, 1), (69, 1)]), (⟨6, by omega⟩, [(53, 2), (63, 2), (70, 1), (54, 1), (47, 1), (62, 1), (49, 1), (69, 1), (57, 1), (52, 1), (60, 1)]), (⟨7, by omega⟩, [(23, 1), (40, 2), (22, 2), (34, 2), (18, 1), (25, 2), (24, 1), (39, 2), (35, 2), (30, 2)]), (⟨8, by omega⟩, [(85, 2), (40, 2), (89, 3), (75, 1), (56, 2), (95, 1), (92, 1), (30, 1), (57, 2), (23, 1), (25, 1), (65, 1), (60, 1)]), (⟨9, by omega⟩, [(89, 2), (60, 1), (83, 1), (52, 1), (85, 1), (61, 2), (95, 2), (49, 2), (75, 2), (40, 2), (92, 1), (31, 1)]), (⟨10, by omega⟩, [(31, 1), (24, 1), (28, 1), (23, 1)]), (⟨11, by omega⟩, [(75, 2), (85, 3), (31, 2), (83, 2), (30, 2), (52, 1), (60, 1), (57, 2), (67, 1), (65, 1), (56, 1), (49, 1)]), (⟨12, by omega⟩, [(65, 2), (67, 3), (25, 2), (22, 3), (89, 2), (83, 3), (60, 2), (52, 3)]), (⟨13, by omega⟩, [(56, 2), (61, 2), (70, 1), (67, 2), (49, 1), (65, 2), (57, 1), (60, 1), (69, 1), (47, 1), (52, 1), (54, 1), (62, 1)]), (⟨14, by omega⟩, [(31, 1), (28, 1), (18, 1), (42, 1)]), (⟨15, by omega⟩, [(23, 2), (31, 2), (92, 2), (83, 3), (56, 2), (22, 1), (95, 2), (57, 1), (89, 1), (25, 1), (61, 1), (85, 1)]), (⟨16, by omega⟩, [(92, 1), (40, 1), (23, 2), (89, 2), (65, 1), (61, 2), (25, 1), (85, 3), (49, 2), (67, 1), (30, 2), (22, 1), (83, 1)]), (⟨17, by omega⟩, [(60, 2), (67, 2), (62, 2), (69, 1), (70, 1), (49, 2), (47, 1), (61, 1), (56, 1), (53, 1), (63, 1)]), (⟨18, by omega⟩, [(98, 3), (75, 3)]), (⟨19, by omega⟩, [(54, 1), (70, 1), (52, 1), (63, 1), (65, 1), (53, 1), (57, 1), (47, 1), (56, 1), (60, 1), (69, 1), (62, 1), (49, 1), (61, 1), (67, 1)]), (⟨20, by omega⟩, [(53, 3), (63, 1), (47, 2), (69, 2), (105, 3), (35, 2), (98, 2), (42, 2), (100, 1)]), (⟨21, by omega⟩, [(102, 3), (70, 2), (63, 2), (53, 1), (24, 3), (39, 2), (69, 2), (28, 2), (47, 1), (100, 1), (35, 1)]), (⟨22, by omega⟩, [(105, 1), (35, 1), (100, 2), (102, 5), (39, 2), (70, 2), (28, 2), (63, 1), (24, 1), (47, 1)]), (⟨23, by omega⟩, [(96, 1), (75, 3)]), (⟨24, by omega⟩, [(54, 3), (34, 3), (62, 3), (18, 6), (111, 2), (109, 3)]), (⟨25, by omega⟩, [(62, 3), (54, 3), (109, 3), (96, 1), (107, 3), (110, 1), (34, 3)]), (⟨26, by omega⟩, [(102, 4), (70, 2), (53, 2), (35, 1), (28, 2), (47, 1), (39, 2), (69, 1), (24, 2), (105, 2)]), (⟨27, by omega⟩, [(60, 1), (89, 1), (65, 1), (25, 1)]), (⟨28, by omega⟩, [(109, 2), (89, 5), (92, 1), (105, 2), (102, 1), (85, 1), (83, 1), (95, 1)]), (⟨29, by omega⟩, [(56, 1), (85, 2), (31, 1), (30, 1), (83, 2), (57, 1), (52, 1), (75, 1), (92, 1), (22, 1), (95, 1), (49, 1), (89, 1), (23, 1), (40, 1), (67, 1), (61, 1)]), (⟨30, by omega⟩, [(102, 3), (85, 3), (83, 3), (92, 3), (111, 1), (89, 3)]), (⟨31, by omega⟩, [(85, 4), (102, 2), (111, 1), (100, 1), (95, 2), (105, 1), (110, 1), (107, 1)]), (⟨32, by omega⟩, [(105, 2), (102, 4), (100, 2), (85, 2), (107, 2), (95, 1), (7, 1)]), (⟨33, by omega⟩, [(42, 1), (63, 1), (69, 1), (100, 1), (35, 1)]), (⟨34, by omega⟩, [(85, 1), (95, 2), (109, 2), (83, 4), (89, 2), (102, 1), (100, 1), (92, 2)]), (⟨35, by omega⟩, [(109, 2), (83, 4), (102, 1), (89, 2), (105, 1), (100, 2), (85, 1)]), (⟨36, by omega⟩, [(98, 1), (63, 1), (100, 1), (47, 1)])]
set_option maxHeartbeats 15000000 in theorem b0_comp_32 : ((m1F20RowOrbs ⟨32, by omega⟩).map fun (b, os) => (b, compressOrbs os)) = b0_clit_32 := by decide
set_option maxHeartbeats 15000000 in theorem b0_chk_32 : checkM1F20RowComp ⟨32, by omega⟩ b0_clit_32 = true := by decide
theorem b0_row_32 : checkM1F20Row ⟨32, by omega⟩ = true := by unfold checkM1F20Row; rw [b0_comp_32]; exact b0_chk_32
def b0_clit_33 : List (Fin 37 × List (Nat × Nat)) := [(⟨0, by omega⟩, [(5, 1)]), (⟨1, by omega⟩, [(33, 4), (42, 4), (21, 4), (28, 4), (19, 4)]), (⟨2, by omega⟩, [(24, 4), (39, 4), (21, 4), (19, 4), (29, 4)]), (⟨3, by omega⟩, [(36, 4), (24, 4), (29, 4), (35, 4), (21, 4)]), (⟨4, by omega⟩, [(68, 4), (59, 4), (36, 4), (48, 8)]), (⟨5, by omega⟩, [(29, 4), (48, 4), (70, 4), (63, 4), (36, 4)]), (⟨6, by omega⟩, [(70, 4), (55, 4), (19, 4), (63, 4), (13, 4)]), (⟨7, by omega⟩, [(33, 4), (21, 4), (35, 4), (28, 4), (13, 4)]), (⟨8, by omega⟩, [(81, 4), (93, 4), (73, 8)]), (⟨9, by omega⟩, [(87, 8), (78, 8), (73, 4)]), (⟨10, by omega⟩, [(39, 4)]), (⟨11, by omega⟩, [(88, 4), (74, 8), (93, 4)]), (⟨12, by omega⟩, [(77, 4), (74, 4), (88, 4), (78, 4)]), (⟨13, by omega⟩, [(53, 4), (68, 4), (47, 4), (59, 4)]), (⟨14, by omega⟩, [(36, 4), (14, 1)]), (⟨15, by omega⟩, [(77, 8), (81, 4)]), (⟨16, by omega⟩, [(93, 8), (76, 4)]), (⟨17, by omega⟩, [(33, 8), (69, 4), (55, 4), (53, 4)]), (⟨18, by omega⟩, [(68, 4), (98, 4)]), (⟨19, by omega⟩, [(19, 4), (29, 4), (47, 4), (69, 4), (48, 4)]), (⟨20, by omega⟩, [(93, 4), (104, 4), (99, 4)]), (⟨21, by omega⟩, [(77, 8), (103, 4)]), (⟨22, by omega⟩, [(77, 8), (93, 4), (101, 4)]), (⟨23, by omega⟩, [(68, 4), (14, 1)]), (⟨24, by omega⟩, [(88, 8), (101, 4), (76, 4)]), (⟨25, by omega⟩, [(101, 4), (104, 4), (76, 4)]), (⟨26, by omega⟩, [(101, 4), (93, 4), (99, 4)]), (⟨27, by omega⟩, [(73, 4)]), (⟨28, by omega⟩, [(70, 4), (53, 4), (100, 4), (28, 8)]), (⟨29, by omega⟩, [(78, 4), (76, 4), (74, 4), (77, 4)]), (⟨30, by omega⟩, [(102, 4), (24, 4), (47, 4), (70, 4), (35, 4)]), (⟨31, by omega⟩, [(105, 4), (53, 4), (98, 4), (47, 4)]), (⟨32, by omega⟩, [(63, 4), (35, 4), (42, 4), (100, 4), (69, 4)]), (⟨33, by omega⟩, [(103, 4), (5, 1)]), (⟨34, by omega⟩, [(105, 4), (102, 8), (39, 4)]), (⟨35, by omega⟩, [(102, 4), (24, 4), (63, 4), (69, 4), (39, 4)]), (⟨36, by omega⟩, [(93, 4)])]
set_option maxHeartbeats 15000000 in theorem b0_comp_33 : ((m1F20RowOrbs ⟨33, by omega⟩).map fun (b, os) => (b, compressOrbs os)) = b0_clit_33 := by decide
set_option maxHeartbeats 15000000 in theorem b0_chk_33 : checkM1F20RowComp ⟨33, by omega⟩ b0_clit_33 = true := by decide
theorem b0_row_33 : checkM1F20Row ⟨33, by omega⟩ = true := by unfold checkM1F20Row; rw [b0_comp_33]; exact b0_chk_33

end GodelAscension.Cayley_AC_6_3_BlocksF20_S16
