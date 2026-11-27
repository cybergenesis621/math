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

namespace GodelAscension.Cayley_AC_6_3_BlocksS4_S29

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

def b1_clit_29 : List (Fin 38 × List (Nat × Nat)) := [(⟨0, by omega⟩, [(7, 1)]), (⟨1, by omega⟩, [(23, 1), (40, 1), (22, 1), (31, 1), (30, 1), (25, 1)]), (⟨2, by omega⟩, [(24, 3), (34, 2), (18, 1), (39, 1), (25, 1), (42, 1), (28, 1), (30, 1), (22, 1)]), (⟨3, by omega⟩, [(18, 2), (28, 1), (22, 1), (23, 2), (31, 1), (25, 1), (35, 2), (40, 1), (39, 1)]), (⟨4, by omega⟩, [(56, 1), (61, 1), (60, 1), (52, 1)]), (⟨5, by omega⟩, [(47, 2), (57, 2), (49, 2), (53, 1), (63, 1), (62, 1), (67, 1), (65, 1), (54, 1)]), (⟨6, by omega⟩, [(67, 1), (65, 1), (49, 1), (57, 1)]), (⟨7, by omega⟩, [(35, 2), (31, 2), (40, 2), (34, 2), (42, 1), (39, 2), (30, 2), (28, 2), (23, 1), (24, 1), (18, 1), (25, 1), (22, 1)]), (⟨8, by omega⟩, [(65, 1), (30, 2), (40, 2), (61, 1), (56, 1), (60, 1), (23, 2), (25, 2), (22, 2), (67, 1), (49, 1), (31, 2), (52, 1), (57, 1)]), (⟨9, by omega⟩, [(75, 2), (52, 2), (60, 2), (85, 4), (89, 3), (83, 3), (95, 2), (49, 1), (61, 1), (57, 1), (25, 1), (56, 1), (22, 1)]), (⟨10, by omega⟩, [(39, 2), (25, 1), (30, 2), (42, 1), (34, 2), (24, 1), (40, 2), (35, 2), (28, 2), (22, 1), (18, 1), (31, 2), (23, 1)]), (⟨11, by omega⟩, [(67, 1), (65, 1), (57, 1), (62, 2), (70, 2), (53, 1), (63, 2), (54, 1), (60, 2), (56, 1), (69, 2), (61, 2), (52, 1), (47, 1)]), (⟨12, by omega⟩, [(83, 3), (49, 2), (57, 2), (95, 2), (22, 1), (85, 4), (89, 3), (40, 1), (31, 1), (65, 1), (23, 2), (25, 1), (67, 1)]), (⟨13, by omega⟩, [(89, 2), (83, 2), (56, 2), (75, 2), (60, 1), (61, 2), (67, 2), (31, 1), (52, 1), (30, 2), (92, 4), (65, 2), (40, 1)]), (⟨14, by omega⟩, [(63, 1), (53, 2), (54, 2), (65, 1), (47, 1), (49, 1), (70, 2), (69, 2), (52, 2), (62, 1), (60, 1), (61, 1), (56, 2), (67, 1)]), (⟨15, by omega⟩, [(75, 1)]), (⟨16, by omega⟩, [(70, 1), (65, 1), (67, 1), (53, 1), (56, 1), (54, 1), (69, 1), (52, 1), (49, 1)]), (⟨17, by omega⟩, [(53, 1), (35, 1), (28, 1), (70, 1), (42, 1), (63, 1), (24, 2), (39, 1)]), (⟨18, by omega⟩, [(102, 2), (69, 3), (98, 1), (70, 1), (47, 1), (105, 1), (100, 1), (39, 1), (28, 1)]), (⟨19, by omega⟩, [(62, 1), (67, 1), (57, 1), (63, 1), (61, 1), (70, 1), (60, 1), (69, 1), (65, 1)]), (⟨20, by omega⟩, [(75, 5), (98, 3), (96, 1)]), (⟨21, by omega⟩, [(47, 2), (100, 1), (28, 1), (35, 2), (63, 1), (39, 1), (102, 2), (53, 1), (105, 1)]), (⟨22, by omega⟩, [(47, 1), (63, 1), (62, 1), (61, 1), (57, 1), (60, 1)]), (⟨23, by omega⟩, [(18, 2), (54, 1), (62, 1), (34, 2)]), (⟨24, by omega⟩, [(107, 2), (18, 2), (109, 2), (62, 1), (54, 1)]), (⟨25, by omega⟩, [(49, 1), (54, 1), (53, 1), (52, 1), (47, 1), (56, 1)]), (⟨26, by omega⟩, [(23, 1), (24, 1), (18, 1), (25, 1), (22, 1)]), (⟨27, by omega⟩, [(35, 1), (69, 1), (47, 1), (39, 1), (28, 1)]), (⟨28, by omega⟩, [(89, 2), (83, 2), (23, 1), (56, 1), (61, 1), (85, 2), (75, 1), (65, 1), (31, 1), (52, 1), (67, 1), (92, 1), (57, 1), (95, 1), (25, 1), (40, 1), (60, 1), (49, 1), (30, 1), (22, 1)]), (⟨29, by omega⟩, [(89, 2), (83, 2), (92, 1), (85, 2), (95, 1), (7, 1)]), (⟨30, by omega⟩, [(105, 3), (100, 3), (92, 3), (110, 1), (102, 2), (89, 2), (83, 2), (111, 1), (107, 1), (95, 2)]), (⟨31, by omega⟩, [(89, 2), (95, 1), (25, 1), (61, 1), (52, 1), (85, 2), (60, 1), (40, 1), (67, 1), (83, 2), (75, 1), (30, 1), (92, 1), (49, 1), (57, 1), (31, 1), (56, 1), (22, 1), (65, 1), (23, 1)]), (⟨32, by omega⟩, [(35, 1), (69, 1), (47, 1), (39, 1), (28, 1), (53, 2), (102, 4), (63, 2), (98, 1), (105, 2), (70, 2), (100, 2), (24, 2), (42, 1)]), (⟨33, by omega⟩, [(83, 3), (100, 1), (107, 2), (95, 2), (85, 4), (102, 2), (109, 2), (89, 3), (105, 1)]), (⟨34, by omega⟩, [(89, 3), (105, 1), (102, 4), (100, 1), (92, 2), (83, 3), (109, 2), (85, 2)]), (⟨35, by omega⟩, [(70, 2), (98, 1), (105, 2), (39, 1), (102, 4), (69, 1), (63, 2), (100, 2), (53, 2), (24, 2), (28, 1), (42, 1), (47, 1), (35, 1)]), (⟨36, by omega⟩, [(109, 4), (62, 4), (54, 4), (107, 1), (18, 2), (96, 1), (111, 2), (34, 4), (110, 1)]), (⟨37, by omega⟩, [(111, 1), (102, 4), (89, 2), (95, 1), (105, 1), (109, 2), (85, 4), (100, 1), (83, 2)])]
set_option maxHeartbeats 15000000 in theorem b1_comp_29 : ((m1S4RowOrbs ⟨29, by omega⟩).map fun (b, os) => (b, compressOrbs os)) = b1_clit_29 := by decide
set_option maxHeartbeats 15000000 in theorem b1_chk_29 : checkM1S4RowComp ⟨29, by omega⟩ b1_clit_29 = true := by decide
theorem b1_row_29 : checkM1S4Row ⟨29, by omega⟩ = true := by unfold checkM1S4Row; rw [b1_comp_29]; exact b1_chk_29

end GodelAscension.Cayley_AC_6_3_BlocksS4_S29
