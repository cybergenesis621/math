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

namespace GodelAscension.Cayley_AC_6_3_BlocksS4_S34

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

def b1_clit_34 : List (Fin 38 × List (Nat × Nat)) := [(⟨0, by omega⟩, [(7, 1)]), (⟨1, by omega⟩, [(22, 1), (42, 1), (34, 2), (23, 2), (35, 1), (31, 2), (40, 2), (25, 1)]), (⟨2, by omega⟩, [(18, 2), (35, 1), (28, 2), (25, 1), (39, 2), (22, 1)]), (⟨3, by omega⟩, [(40, 1), (30, 2), (39, 1), (24, 2), (28, 1), (31, 1), (34, 1)]), (⟨4, by omega⟩, [(63, 1), (67, 1), (54, 1), (70, 3), (62, 1), (65, 1), (53, 1)]), (⟨5, by omega⟩, [(61, 1), (52, 1), (69, 3), (60, 1), (47, 1), (57, 1), (56, 1), (49, 1)]), (⟨6, by omega⟩, [(70, 1), (54, 1), (69, 1), (47, 1), (52, 1), (62, 1), (60, 1)]), (⟨7, by omega⟩, [(18, 2), (25, 2), (28, 1), (34, 1), (24, 2), (23, 2), (31, 1), (40, 1), (22, 2), (39, 1), (35, 2), (42, 1), (30, 2)]), (⟨8, by omega⟩, [(83, 2), (61, 3), (95, 1), (56, 3), (60, 1), (85, 4), (65, 1), (67, 1), (89, 2), (30, 2), (31, 1), (23, 1), (52, 1), (40, 1)]), (⟨9, by omega⟩, [(92, 3), (67, 2), (83, 2), (75, 1), (30, 1), (89, 2), (95, 2), (49, 3), (57, 3), (65, 2), (25, 1), (22, 1)]), (⟨10, by omega⟩, [(35, 2), (23, 2), (39, 1), (31, 1), (30, 2), (24, 2), (40, 1), (34, 1), (42, 1), (18, 2), (28, 1), (25, 2), (22, 2)]), (⟨11, by omega⟩, [(53, 1), (63, 2), (56, 1), (61, 2), (47, 1), (62, 1), (49, 2), (65, 2), (57, 1), (60, 1), (54, 1), (52, 1), (67, 1)]), (⟨12, by omega⟩, [(40, 3), (60, 2), (23, 2), (31, 3), (25, 1), (49, 1), (95, 1), (22, 1), (85, 3), (52, 2), (65, 1), (92, 1), (75, 1), (67, 1), (57, 1)]), (⟨13, by omega⟩, [(89, 4), (85, 1), (23, 1), (83, 4), (22, 2), (75, 2), (25, 2), (60, 1), (61, 1), (52, 1), (30, 1), (56, 1)]), (⟨14, by omega⟩, [(60, 1), (54, 1), (56, 2), (67, 2), (53, 2), (65, 1), (49, 1), (57, 2), (62, 1), (52, 1), (61, 1), (47, 1), (63, 1)]), (⟨15, by omega⟩, [(75, 2), (98, 1)]), (⟨16, by omega⟩, [(53, 1), (57, 1), (47, 1), (54, 1), (52, 1), (62, 1), (56, 1), (60, 1), (67, 1)]), (⟨17, by omega⟩, [(98, 1), (28, 1), (102, 3), (53, 2), (35, 2), (63, 2), (39, 1)]), (⟨18, by omega⟩, [(102, 1), (47, 2), (100, 2), (105, 2), (24, 2), (39, 1), (42, 1), (28, 1)]), (⟨19, by omega⟩, [(63, 1), (62, 1), (47, 1), (65, 1), (52, 1), (61, 1), (54, 1), (60, 1), (49, 1)]), (⟨20, by omega⟩, [(98, 2), (96, 1), (75, 4)]), (⟨21, by omega⟩, [(53, 1), (70, 2), (105, 1), (69, 2), (100, 1), (63, 1), (24, 1), (102, 1)]), (⟨22, by omega⟩, [(65, 1), (70, 1), (63, 1), (69, 1), (49, 1), (61, 1)]), (⟨23, by omega⟩, [(109, 2), (54, 1), (96, 1), (111, 1), (18, 1), (62, 1)]), (⟨24, by omega⟩, [(62, 1), (34, 2), (111, 1), (54, 1), (110, 1), (107, 1), (18, 1)]), (⟨25, by omega⟩, [(53, 1), (56, 1), (70, 1), (67, 1), (69, 1), (57, 1)]), (⟨26, by omega⟩, [(31, 1), (34, 1), (28, 1), (39, 1), (40, 1)]), (⟨27, by omega⟩, [(63, 1), (102, 1), (100, 1), (105, 1), (53, 1), (24, 1)]), (⟨28, by omega⟩, [(83, 2), (89, 2), (57, 1), (52, 1), (75, 1), (85, 2), (56, 1), (31, 1), (30, 1), (60, 1), (65, 1), (95, 1), (92, 1), (22, 1), (49, 1), (67, 1), (61, 1), (23, 1), (40, 1), (25, 1)]), (⟨29, by omega⟩, [(100, 1), (102, 4), (83, 3), (105, 1), (92, 2), (85, 2), (109, 2), (89, 3)]), (⟨30, by omega⟩, [(102, 2), (109, 2), (85, 4), (83, 3), (100, 1), (89, 3), (105, 1), (107, 2), (95, 2)]), (⟨31, by omega⟩, [(75, 1), (85, 2), (65, 1), (31, 1), (89, 2), (52, 1), (83, 2), (23, 1), (56, 1), (61, 1), (92, 1), (57, 1), (67, 1), (25, 1), (95, 1), (49, 1), (30, 1), (40, 1), (60, 1), (22, 1)]), (⟨32, by omega⟩, [(102, 3), (98, 1), (70, 2), (42, 1), (100, 1), (47, 2), (39, 2), (69, 2), (63, 1), (53, 1), (35, 2), (28, 2), (105, 1), (24, 1)]), (⟨33, by omega⟩, [(89, 2), (85, 4), (107, 1), (83, 2), (92, 2), (110, 1), (109, 1), (100, 1), (105, 1)]), (⟨34, by omega⟩, [(109, 1), (102, 4), (111, 2), (105, 1), (89, 2), (95, 2), (83, 2), (100, 1), (7, 1)]), (⟨35, by omega⟩, [(105, 1), (63, 1), (102, 3), (35, 2), (70, 2), (69, 2), (47, 2), (39, 2), (28, 2), (53, 1), (98, 1), (24, 1), (100, 1), (42, 1)]), (⟨36, by omega⟩, [(54, 4), (109, 4), (34, 4), (62, 4), (107, 2), (18, 4)]), (⟨37, by omega⟩, [(105, 2), (85, 2), (89, 2), (83, 2), (95, 2), (100, 2), (92, 2), (102, 2)])]
set_option maxHeartbeats 15000000 in theorem b1_comp_34 : ((m1S4RowOrbs ⟨34, by omega⟩).map fun (b, os) => (b, compressOrbs os)) = b1_clit_34 := by decide
set_option maxHeartbeats 15000000 in theorem b1_chk_34 : checkM1S4RowComp ⟨34, by omega⟩ b1_clit_34 = true := by decide
theorem b1_row_34 : checkM1S4Row ⟨34, by omega⟩ = true := by unfold checkM1S4Row; rw [b1_comp_34]; exact b1_chk_34

end GodelAscension.Cayley_AC_6_3_BlocksS4_S34
