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

namespace GodelAscension.Cayley_AC_6_3_BlocksF20_S12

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

def b0_clit_24 : List (Fin 37 × List (Nat × Nat)) := [(⟨0, by omega⟩, [(6, 1)]), (⟨1, by omega⟩, [(34, 4), (17, 4), (32, 8), (18, 4)]), (⟨2, by omega⟩, [(34, 4), (41, 3), (38, 3), (17, 4), (18, 4), (32, 2)]), (⟨3, by omega⟩, [(17, 4), (34, 4), (18, 4), (32, 2), (41, 3), (38, 3)]), (⟨4, by omega⟩, [(51, 6), (54, 3), (62, 3), (32, 3), (66, 3), (44, 1)]), (⟨5, by omega⟩, [(51, 6), (66, 3), (54, 3), (62, 3), (32, 3), (44, 1)]), (⟨6, by omega⟩, [(62, 3), (51, 6), (54, 3), (32, 3), (66, 3), (44, 1)]), (⟨7, by omega⟩, [(34, 4), (32, 2), (38, 3), (18, 4), (17, 4), (41, 3)]), (⟨8, by omega⟩, [(91, 3), (88, 2), (79, 3), (86, 3), (76, 2), (84, 2)]), (⟨9, by omega⟩, [(84, 2), (88, 2), (76, 2), (86, 3), (79, 3), (91, 3)]), (⟨10, by omega⟩, [(34, 1), (32, 2), (18, 1), (17, 1)]), (⟨11, by omega⟩, [(86, 3), (84, 2), (91, 3), (88, 2), (76, 2), (79, 3)]), (⟨12, by omega⟩, [(84, 5), (88, 5), (76, 5)]), (⟨13, by omega⟩, [(54, 3), (51, 6), (62, 3), (32, 3), (66, 3), (44, 1)]), (⟨14, by omega⟩, [(17, 1), (34, 1), (18, 1), (32, 2)]), (⟨15, by omega⟩, [(86, 3), (84, 2), (91, 3), (88, 2), (79, 3), (76, 2)]), (⟨16, by omega⟩, [(91, 3), (79, 3), (88, 2), (86, 3), (84, 2), (76, 2)]), (⟨17, by omega⟩, [(62, 3), (32, 3), (54, 3), (51, 6), (66, 3), (44, 1)]), (⟨18, by omega⟩, [(96, 3), (38, 6), (97, 1)]), (⟨19, by omega⟩, [(62, 3), (51, 6), (66, 3), (54, 3), (32, 3), (44, 1)]), (⟨20, by omega⟩, [(101, 4), (88, 8), (76, 4)]), (⟨21, by omega⟩, [(101, 4), (104, 3), (88, 2), (76, 4)]), (⟨22, by omega⟩, [(101, 4), (76, 4), (88, 2), (104, 3)]), (⟨23, by omega⟩, [(97, 2), (38, 3)]), (⟨24, by omega⟩, [(86, 6), (108, 6), (106, 1), (6, 1)]), (⟨25, by omega⟩, [(86, 12), (108, 3)]), (⟨26, by omega⟩, [(101, 4), (104, 3), (88, 2), (76, 4)]), (⟨27, by omega⟩, [(76, 1), (84, 1), (88, 1)]), (⟨28, by omega⟩, [(34, 4), (96, 1), (107, 2), (109, 4), (18, 2), (54, 2), (110, 1), (62, 2)]), (⟨29, by omega⟩, [(86, 3), (91, 3), (84, 2), (88, 2), (79, 3), (76, 2)]), (⟨30, by omega⟩, [(111, 2), (54, 6), (62, 6), (107, 3)]), (⟨31, by omega⟩, [(111, 2), (62, 3), (54, 3), (34, 3), (109, 3), (18, 6)]), (⟨32, by omega⟩, [(54, 3), (109, 3), (34, 3), (18, 6), (62, 3), (111, 2)]), (⟨33, by omega⟩, [(88, 2), (101, 1), (76, 1)]), (⟨34, by omega⟩, [(34, 4), (62, 2), (18, 2), (109, 4), (96, 1), (110, 1), (54, 2), (107, 2)]), (⟨35, by omega⟩, [(109, 4), (110, 1), (34, 4), (62, 2), (96, 1), (54, 2), (18, 2), (107, 2)]), (⟨36, by omega⟩, [(88, 2), (101, 1), (76, 1)])]
set_option maxHeartbeats 15000000 in theorem b0_comp_24 : ((m1F20RowOrbs ⟨24, by omega⟩).map fun (b, os) => (b, compressOrbs os)) = b0_clit_24 := by decide
set_option maxHeartbeats 15000000 in theorem b0_chk_24 : checkM1F20RowComp ⟨24, by omega⟩ b0_clit_24 = true := by decide
theorem b0_row_24 : checkM1F20Row ⟨24, by omega⟩ = true := by unfold checkM1F20Row; rw [b0_comp_24]; exact b0_chk_24
def b0_clit_25 : List (Fin 37 × List (Nat × Nat)) := [(⟨0, by omega⟩, [(6, 1)]), (⟨1, by omega⟩, [(34, 4), (18, 4), (41, 4), (17, 4), (38, 4)]), (⟨2, by omega⟩, [(34, 4), (32, 6), (18, 4), (17, 4), (41, 1), (38, 1)]), (⟨3, by omega⟩, [(17, 4), (34, 4), (38, 1), (32, 6), (18, 4), (41, 1)]), (⟨4, by omega⟩, [(62, 3), (51, 6), (54, 3), (66, 3), (32, 3), (44, 1)]), (⟨5, by omega⟩, [(51, 6), (32, 3), (54, 3), (66, 3), (62, 3), (44, 1)]), (⟨6, by omega⟩, [(54, 3), (62, 3), (51, 6), (32, 3), (66, 3), (44, 1)]), (⟨7, by omega⟩, [(34, 4), (41, 1), (32, 6), (18, 4), (17, 4), (38, 1)]), (⟨8, by omega⟩, [(84, 3), (91, 2), (88, 3), (76, 3), (86, 2), (79, 2)]), (⟨9, by omega⟩, [(86, 2), (79, 2), (84, 3), (76, 3), (88, 3), (91, 2)]), (⟨10, by omega⟩, [(34, 1), (38, 1), (18, 1), (17, 1), (41, 1)]), (⟨11, by omega⟩, [(88, 3), (91, 2), (84, 3), (76, 3), (86, 2), (79, 2)]), (⟨12, by omega⟩, [(91, 5), (86, 5), (79, 5)]), (⟨13, by omega⟩, [(51, 6), (54, 3), (32, 3), (62, 3), (66, 3), (44, 1)]), (⟨14, by omega⟩, [(17, 1), (34, 1), (18, 1), (41, 1), (38, 1)]), (⟨15, by omega⟩, [(84, 3), (86, 2), (88, 3), (91, 2), (76, 3), (79, 2)]), (⟨16, by omega⟩, [(88, 3), (84, 3), (86, 2), (91, 2), (79, 2), (76, 3)]), (⟨17, by omega⟩, [(51, 6), (66, 3), (32, 3), (62, 3), (54, 3), (44, 1)]), (⟨18, by omega⟩, [(97, 3), (38, 6), (96, 1)]), (⟨19, by omega⟩, [(54, 3), (51, 6), (32, 3), (62, 3), (66, 3), (44, 1)]), (⟨20, by omega⟩, [(101, 4), (76, 4), (104, 4)]), (⟨21, by omega⟩, [(101, 4), (88, 6), (76, 4), (104, 1)]), (⟨22, by omega⟩, [(101, 4), (104, 1), (88, 6), (76, 4)]), (⟨23, by omega⟩, [(96, 2), (38, 3)]), (⟨24, by omega⟩, [(86, 12), (108, 3)]), (⟨25, by omega⟩, [(108, 6), (86, 6), (106, 1), (6, 1)]), (⟨26, by omega⟩, [(101, 4), (88, 6), (76, 4), (104, 1)]), (⟨27, by omega⟩, [(79, 1), (91, 1), (86, 1)]), (⟨28, by omega⟩, [(62, 4), (111, 2), (18, 4), (54, 4), (107, 1), (34, 2), (109, 2)]), (⟨29, by omega⟩, [(88, 3), (84, 3), (91, 2), (86, 2), (76, 3), (79, 2)]), (⟨30, by omega⟩, [(96, 1), (34, 6), (109, 6), (110, 1), (18, 6)]), (⟨31, by omega⟩, [(110, 1), (109, 3), (34, 3), (96, 1), (54, 3), (62, 3), (107, 3)]), (⟨32, by omega⟩, [(109, 3), (62, 3), (54, 3), (107, 3), (34, 3), (96, 1), (110, 1)]), (⟨33, by omega⟩, [(101, 1), (104, 1), (76, 1)]), (⟨34, by omega⟩, [(54, 4), (34, 2), (62, 4), (111, 2), (109, 2), (18, 4), (107, 1)]), (⟨35, by omega⟩, [(54, 4), (111, 2), (18, 4), (62, 4), (109, 2), (34, 2), (107, 1)]), (⟨36, by omega⟩, [(104, 1), (101, 1), (76, 1)])]
set_option maxHeartbeats 15000000 in theorem b0_comp_25 : ((m1F20RowOrbs ⟨25, by omega⟩).map fun (b, os) => (b, compressOrbs os)) = b0_clit_25 := by decide
set_option maxHeartbeats 15000000 in theorem b0_chk_25 : checkM1F20RowComp ⟨25, by omega⟩ b0_clit_25 = true := by decide
theorem b0_row_25 : checkM1F20Row ⟨25, by omega⟩ = true := by unfold checkM1F20Row; rw [b0_comp_25]; exact b0_chk_25

end GodelAscension.Cayley_AC_6_3_BlocksF20_S12
