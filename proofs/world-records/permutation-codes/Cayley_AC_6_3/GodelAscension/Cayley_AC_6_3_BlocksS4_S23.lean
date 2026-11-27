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

namespace GodelAscension.Cayley_AC_6_3_BlocksS4_S23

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

def b1_clit_23 : List (Fin 38 × List (Nat × Nat)) := [(⟨0, by omega⟩, [(6, 1)]), (⟨1, by omega⟩, [(17, 6), (41, 3), (32, 3)]), (⟨2, by omega⟩, [(18, 6), (32, 3), (38, 3)]), (⟨3, by omega⟩, [(34, 6), (17, 3), (18, 3)]), (⟨4, by omega⟩, [(51, 6), (32, 3)]), (⟨5, by omega⟩, [(62, 3), (66, 3), (54, 3), (44, 3)]), (⟨6, by omega⟩, [(32, 3), (66, 3), (44, 1)]), (⟨7, by omega⟩, [(34, 6), (17, 3), (32, 6), (38, 3), (18, 3), (41, 3)]), (⟨8, by omega⟩, [(91, 3), (84, 3), (79, 3)]), (⟨9, by omega⟩, [(88, 3), (86, 3), (79, 6), (76, 9)]), (⟨10, by omega⟩, [(34, 6), (17, 3), (41, 3), (32, 6), (18, 3), (38, 3)]), (⟨11, by omega⟩, [(54, 3), (62, 6), (51, 9), (32, 3), (66, 3)]), (⟨12, by omega⟩, [(91, 6), (86, 3), (84, 9), (79, 3), (76, 3)]), (⟨13, by omega⟩, [(86, 6), (91, 3), (88, 9)]), (⟨14, by omega⟩, [(51, 9), (32, 3), (54, 6), (66, 3), (62, 3)]), (⟨15, by omega⟩, [(38, 3)]), (⟨16, by omega⟩, [(51, 3), (66, 3), (54, 3), (32, 3)]), (⟨17, by omega⟩, [(88, 3)]), (⟨18, by omega⟩, [(88, 3), (76, 6), (104, 3)]), (⟨19, by omega⟩, [(51, 3), (32, 3), (62, 3), (66, 3)]), (⟨20, by omega⟩, [(97, 3), (96, 3), (38, 6)]), (⟨21, by omega⟩, [(101, 6), (76, 3)]), (⟨22, by omega⟩, [(62, 3), (51, 3), (44, 1)]), (⟨23, by omega⟩, [(86, 3), (6, 1)]), (⟨24, by omega⟩, [(108, 3), (86, 3), (106, 1)]), (⟨25, by omega⟩, [(54, 3), (51, 3), (44, 1)]), (⟨26, by omega⟩, [(17, 3), (18, 3)]), (⟨27, by omega⟩, [(76, 3)]), (⟨28, by omega⟩, [(86, 3), (91, 3), (84, 3), (88, 3), (76, 3), (79, 3)]), (⟨29, by omega⟩, [(62, 3), (34, 6), (54, 3), (18, 6)]), (⟨30, by omega⟩, [(109, 6), (62, 3), (54, 3), (18, 6), (107, 6)]), (⟨31, by omega⟩, [(88, 3), (84, 3), (91, 3), (86, 3), (79, 3), (76, 3)]), (⟨32, by omega⟩, [(101, 6), (104, 3), (88, 6), (76, 3)]), (⟨33, by omega⟩, [(111, 3), (62, 3), (110, 3), (54, 3), (34, 6), (18, 3), (107, 3)]), (⟨34, by omega⟩, [(111, 3), (54, 3), (96, 3), (109, 6), (18, 3), (62, 3)]), (⟨35, by omega⟩, [(101, 6), (88, 6), (76, 3), (104, 3)]), (⟨36, by omega⟩, [(86, 12), (108, 6)]), (⟨37, by omega⟩, [(109, 6), (34, 6), (62, 6), (54, 6)])]
set_option maxHeartbeats 15000000 in theorem b1_comp_23 : ((m1S4RowOrbs ⟨23, by omega⟩).map fun (b, os) => (b, compressOrbs os)) = b1_clit_23 := by decide
set_option maxHeartbeats 15000000 in theorem b1_chk_23 : checkM1S4RowComp ⟨23, by omega⟩ b1_clit_23 = true := by decide
theorem b1_row_23 : checkM1S4Row ⟨23, by omega⟩ = true := by unfold checkM1S4Row; rw [b1_comp_23]; exact b1_chk_23

end GodelAscension.Cayley_AC_6_3_BlocksS4_S23
