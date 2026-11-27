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

namespace GodelAscension.Cayley_AC_6_3_BlocksS4_S36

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

def b1_clit_36 : List (Fin 38 × List (Nat × Nat)) := [(⟨0, by omega⟩, [(6, 1)]), (⟨1, by omega⟩, [(38, 1), (32, 2), (18, 2), (34, 4), (17, 2), (41, 1)]), (⟨2, by omega⟩, [(34, 4), (18, 2), (41, 1), (32, 2), (17, 2), (38, 1)]), (⟨3, by omega⟩, [(17, 2), (41, 2), (32, 4), (18, 2), (38, 2)]), (⟨4, by omega⟩, [(54, 2), (62, 2), (66, 2), (51, 4), (32, 2)]), (⟨5, by omega⟩, [(51, 4), (32, 2), (54, 2), (62, 2), (66, 2)]), (⟨6, by omega⟩, [(54, 2), (62, 2), (51, 4)]), (⟨7, by omega⟩, [(18, 6), (32, 4), (38, 2), (17, 6), (34, 4), (41, 2)]), (⟨8, by omega⟩, [(88, 4), (86, 4), (76, 2), (79, 2), (91, 4), (84, 4)]), (⟨9, by omega⟩, [(86, 4), (88, 4), (91, 4), (84, 4), (79, 2), (76, 2)]), (⟨10, by omega⟩, [(34, 4), (17, 6), (18, 6), (38, 2), (32, 4), (41, 2)]), (⟨11, by omega⟩, [(51, 6), (62, 3), (54, 3), (66, 4), (44, 2), (32, 4)]), (⟨12, by omega⟩, [(91, 2), (84, 2), (79, 4), (76, 4), (88, 2), (86, 2)]), (⟨13, by omega⟩, [(84, 2), (91, 2), (86, 2), (79, 4), (76, 4), (88, 2)]), (⟨14, by omega⟩, [(66, 4), (32, 4), (54, 3), (51, 6), (62, 3), (44, 2)]), (⟨15, by omega⟩, [(97, 1), (96, 1), (38, 1)]), (⟨16, by omega⟩, [(62, 2), (54, 2), (44, 1), (51, 4), (66, 1), (32, 1)]), (⟨17, by omega⟩, [(88, 2), (104, 1), (76, 2), (101, 4)]), (⟨18, by omega⟩, [(101, 4), (76, 2), (104, 1), (88, 2)]), (⟨19, by omega⟩, [(51, 4), (62, 2), (66, 1), (54, 2), (32, 1), (44, 1)]), (⟨20, by omega⟩, [(38, 8), (97, 2), (96, 2)]), (⟨21, by omega⟩, [(88, 4), (76, 2), (104, 2)]), (⟨22, by omega⟩, [(66, 2), (32, 2), (54, 1), (62, 1), (51, 2)]), (⟨23, by omega⟩, [(108, 2), (86, 4)]), (⟨24, by omega⟩, [(86, 4), (108, 2)]), (⟨25, by omega⟩, [(54, 1), (51, 2), (62, 1), (66, 2), (32, 2)]), (⟨26, by omega⟩, [(34, 2), (38, 1), (32, 2), (41, 1)]), (⟨27, by omega⟩, [(101, 2), (104, 1), (88, 2)]), (⟨28, by omega⟩, [(86, 3), (76, 3), (79, 3), (88, 3), (84, 3), (91, 3)]), (⟨29, by omega⟩, [(54, 4), (109, 4), (62, 4), (18, 2), (107, 1), (34, 4), (111, 2), (96, 1), (110, 1)]), (⟨30, by omega⟩, [(111, 2), (109, 4), (54, 4), (96, 1), (62, 4), (110, 1), (107, 1), (34, 4), (18, 2)]), (⟨31, by omega⟩, [(91, 3), (86, 3), (84, 3), (88, 3), (76, 3), (79, 3)]), (⟨32, by omega⟩, [(88, 4), (104, 2), (101, 4), (76, 6)]), (⟨33, by omega⟩, [(18, 4), (54, 4), (34, 4), (62, 4), (107, 2), (109, 4)]), (⟨34, by omega⟩, [(34, 4), (62, 4), (109, 4), (54, 4), (107, 2), (18, 4)]), (⟨35, by omega⟩, [(76, 6), (101, 4), (104, 2), (88, 4)]), (⟨36, by omega⟩, [(86, 10), (108, 5), (106, 1), (6, 1)]), (⟨37, by omega⟩, [(34, 2), (54, 2), (111, 2), (110, 1), (107, 3), (18, 6), (109, 2), (62, 2), (96, 1)])]
set_option maxHeartbeats 15000000 in theorem b1_comp_36 : ((m1S4RowOrbs ⟨36, by omega⟩).map fun (b, os) => (b, compressOrbs os)) = b1_clit_36 := by decide
set_option maxHeartbeats 15000000 in theorem b1_chk_36 : checkM1S4RowComp ⟨36, by omega⟩ b1_clit_36 = true := by decide
theorem b1_row_36 : checkM1S4Row ⟨36, by omega⟩ = true := by unfold checkM1S4Row; rw [b1_comp_36]; exact b1_chk_36

end GodelAscension.Cayley_AC_6_3_BlocksS4_S36
