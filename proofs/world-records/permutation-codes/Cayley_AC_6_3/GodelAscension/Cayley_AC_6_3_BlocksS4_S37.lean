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

namespace GodelAscension.Cayley_AC_6_3_BlocksS4_S37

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

def b1_clit_37 : List (Fin 38 × List (Nat × Nat)) := [(⟨0, by omega⟩, [(7, 1)]), (⟨1, by omega⟩, [(39, 1), (35, 2), (18, 1), (31, 1), (30, 2), (40, 1), (28, 1), (24, 1), (23, 1)]), (⟨2, by omega⟩, [(28, 1), (30, 2), (24, 1), (40, 1), (35, 2), (23, 1), (31, 1), (39, 1), (18, 1)]), (⟨3, by omega⟩, [(25, 2), (42, 2), (34, 2), (22, 2)]), (⟨4, by omega⟩, [(56, 1), (60, 1), (52, 1), (62, 1), (61, 1), (63, 1), (65, 1), (67, 1), (53, 1), (54, 1)]), (⟨5, by omega⟩, [(53, 1), (62, 1), (65, 1), (54, 1), (60, 1), (63, 1), (61, 1), (67, 1), (56, 1), (52, 1)]), (⟨6, by omega⟩, [(53, 2), (63, 2), (56, 2), (61, 2)]), (⟨7, by omega⟩, [(28, 2), (18, 2), (39, 2), (25, 2), (31, 2), (34, 2), (40, 2), (23, 2), (24, 2), (22, 2)]), (⟨8, by omega⟩, [(92, 2), (65, 1), (75, 2), (89, 3), (31, 2), (52, 1), (85, 2), (83, 3), (40, 2), (25, 1), (23, 2), (22, 1), (60, 1), (67, 1)]), (⟨9, by omega⟩, [(83, 3), (89, 3), (22, 1), (75, 2), (52, 1), (85, 2), (40, 2), (60, 1), (92, 2), (23, 2), (67, 1), (31, 2), (65, 1), (25, 1)]), (⟨10, by omega⟩, [(18, 2), (39, 2), (22, 2), (24, 2), (34, 2), (23, 2), (25, 2), (40, 2), (28, 2), (31, 2)]), (⟨11, by omega⟩, [(65, 1), (49, 2), (57, 2), (69, 2), (52, 1), (47, 2), (70, 2), (54, 1), (67, 1), (60, 1), (62, 1)]), (⟨12, by omega⟩, [(52, 1), (61, 2), (89, 1), (95, 2), (85, 2), (56, 2), (83, 1), (49, 2), (67, 1), (57, 2), (30, 2), (60, 1), (25, 1), (22, 1), (65, 1)]), (⟨13, by omega⟩, [(57, 2), (25, 1), (95, 2), (60, 1), (85, 2), (65, 1), (30, 2), (22, 1), (49, 2), (61, 2), (67, 1), (83, 1), (56, 2), (89, 1), (52, 1)]), (⟨14, by omega⟩, [(57, 2), (67, 1), (49, 2), (54, 1), (47, 2), (62, 1), (70, 2), (60, 1), (69, 2), (52, 1), (65, 1)]), (⟨15, by omega⟩, [(98, 1), (96, 1)]), (⟨16, by omega⟩, [(61, 1), (69, 1), (57, 1), (47, 1), (70, 1), (56, 1), (63, 1), (53, 1), (49, 1)]), (⟨17, by omega⟩, [(102, 2), (105, 1), (47, 1), (53, 1), (100, 1), (63, 1), (70, 2), (69, 1), (35, 1)]), (⟨18, by omega⟩, [(70, 2), (100, 1), (69, 1), (63, 1), (105, 1), (53, 1), (102, 2), (35, 1), (47, 1)]), (⟨19, by omega⟩, [(63, 1), (47, 1), (49, 1), (70, 1), (69, 1), (53, 1), (61, 1), (56, 1), (57, 1)]), (⟨20, by omega⟩, [(75, 6), (98, 2)]), (⟨21, by omega⟩, [(39, 2), (98, 2), (102, 2), (28, 2), (42, 2), (24, 2)]), (⟨22, by omega⟩, [(54, 1), (52, 1), (65, 1), (67, 1), (62, 1), (60, 1)]), (⟨23, by omega⟩, [(54, 2), (34, 2), (62, 2), (109, 2)]), (⟨24, by omega⟩, [(109, 2), (62, 2), (54, 2), (34, 2)]), (⟨25, by omega⟩, [(67, 1), (62, 1), (54, 1), (60, 1), (65, 1), (52, 1)]), (⟨26, by omega⟩, [(35, 2), (42, 1), (30, 2)]), (⟨27, by omega⟩, [(102, 2), (98, 1), (70, 2), (42, 1)]), (⟨28, by omega⟩, [(67, 1), (83, 2), (57, 1), (92, 1), (25, 1), (95, 1), (56, 1), (23, 1), (89, 2), (85, 2), (61, 1), (31, 1), (65, 1), (75, 1), (52, 1), (22, 1), (60, 1), (40, 1), (49, 1), (30, 1)]), (⟨29, by omega⟩, [(109, 2), (102, 4), (85, 4), (89, 2), (105, 1), (83, 2), (100, 1), (111, 1), (95, 1)]), (⟨30, by omega⟩, [(83, 2), (111, 1), (95, 1), (102, 4), (100, 1), (85, 4), (109, 2), (89, 2), (105, 1)]), (⟨31, by omega⟩, [(83, 2), (89, 2), (49, 1), (75, 1), (60, 1), (85, 2), (61, 1), (67, 1), (65, 1), (95, 1), (56, 1), (40, 1), (92, 1), (23, 1), (22, 1), (30, 1), (52, 1), (25, 1), (31, 1), (57, 1)]), (⟨32, by omega⟩, [(28, 2), (69, 2), (35, 2), (47, 2), (39, 2), (24, 2), (100, 2), (105, 2), (102, 2), (53, 2), (63, 2)]), (⟨33, by omega⟩, [(92, 2), (105, 2), (102, 2), (100, 2), (89, 2), (83, 2), (85, 2), (95, 2)]), (⟨34, by omega⟩, [(95, 2), (100, 2), (105, 2), (92, 2), (83, 2), (85, 2), (102, 2), (89, 2)]), (⟨35, by omega⟩, [(28, 2), (69, 2), (47, 2), (105, 2), (102, 2), (53, 2), (63, 2), (100, 2), (24, 2), (35, 2), (39, 2)]), (⟨36, by omega⟩, [(18, 6), (54, 2), (109, 2), (107, 3), (111, 2), (62, 2), (34, 2), (110, 1), (96, 1)]), (⟨37, by omega⟩, [(83, 4), (89, 4), (107, 3), (110, 1), (92, 2), (109, 2), (7, 1)])]
set_option maxHeartbeats 15000000 in theorem b1_comp_37 : ((m1S4RowOrbs ⟨37, by omega⟩).map fun (b, os) => (b, compressOrbs os)) = b1_clit_37 := by decide
set_option maxHeartbeats 15000000 in theorem b1_chk_37 : checkM1S4RowComp ⟨37, by omega⟩ b1_clit_37 = true := by decide
theorem b1_row_37 : checkM1S4Row ⟨37, by omega⟩ = true := by unfold checkM1S4Row; rw [b1_comp_37]; exact b1_chk_37

end GodelAscension.Cayley_AC_6_3_BlocksS4_S37
