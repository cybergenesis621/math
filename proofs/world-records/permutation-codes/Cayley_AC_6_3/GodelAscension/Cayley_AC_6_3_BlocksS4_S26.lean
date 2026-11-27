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

namespace GodelAscension.Cayley_AC_6_3_BlocksS4_S26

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

def b1_clit_26 : List (Fin 38 × List (Nat × Nat)) := [(⟨0, by omega⟩, [(1, 1)]), (⟨1, by omega⟩, [(20, 4), (21, 4), (17, 4)]), (⟨2, by omega⟩, [(20, 4), (21, 4), (17, 4)]), (⟨3, by omega⟩, [(21, 8), (41, 4)]), (⟨4, by omega⟩, [(19, 4), (16, 4), (15, 4)]), (⟨5, by omega⟩, [(19, 4), (16, 4), (15, 4)]), (⟨6, by omega⟩, [(13, 4)]), (⟨7, by omega⟩, [(12, 4), (9, 4), (10, 4)]), (⟨8, by omega⟩, [(15, 4), (16, 4), (20, 4), (25, 4), (22, 4), (23, 4)]), (⟨9, by omega⟩, [(15, 4), (16, 4), (20, 4), (25, 4), (22, 4), (23, 4)]), (⟨10, by omega⟩, [(12, 4), (9, 4), (10, 4)]), (⟨11, by omega⟩, [(32, 4), (36, 4), (29, 4), (27, 4), (33, 4), (37, 4)]), (⟨12, by omega⟩, [(30, 4), (40, 4), (26, 4), (27, 4), (31, 4), (37, 4)]), (⟨13, by omega⟩, [(37, 4), (26, 4), (27, 4), (30, 4), (31, 4), (40, 4)]), (⟨14, by omega⟩, [(37, 4), (29, 4), (27, 4), (32, 4), (33, 4), (36, 4)]), (⟨15, by omega⟩, [(14, 1)]), (⟨16, by omega⟩, [(11, 4)]), (⟨17, by omega⟩, [(24, 4), (21, 4), (19, 4)]), (⟨18, by omega⟩, [(24, 4), (21, 4), (19, 4)]), (⟨19, by omega⟩, [(11, 4)]), (⟨20, by omega⟩, [(26, 8), (38, 4)]), (⟨21, by omega⟩, [(29, 8), (42, 4)]), (⟨22, by omega⟩, [(8, 4)]), (⟨23, by omega⟩, [(18, 4), (17, 4)]), (⟨24, by omega⟩, [(18, 4), (17, 4)]), (⟨25, by omega⟩, [(8, 4)]), (⟨26, by omega⟩, [(1, 1)]), (⟨27, by omega⟩, [(13, 4), (14, 1)]), (⟨28, by omega⟩, [(12, 4), (8, 4), (10, 4), (9, 4), (11, 4)]), (⟨29, by omega⟩, [(25, 4), (18, 4), (23, 4), (22, 4), (24, 4)]), (⟨30, by omega⟩, [(25, 4), (18, 4), (23, 4), (22, 4), (24, 4)]), (⟨31, by omega⟩, [(12, 4), (8, 4), (10, 4), (9, 4), (11, 4)]), (⟨32, by omega⟩, [(36, 4), (35, 4), (28, 4), (39, 4), (33, 4), (21, 4)]), (⟨33, by omega⟩, [(40, 4), (34, 4), (28, 4), (39, 4), (31, 4)]), (⟨34, by omega⟩, [(39, 4), (31, 4), (40, 4), (28, 4), (34, 4)]), (⟨35, by omega⟩, [(21, 4), (39, 4), (33, 4), (36, 4), (28, 4), (35, 4)]), (⟨36, by omega⟩, [(32, 8), (34, 8), (41, 4), (38, 4)]), (⟨37, by omega⟩, [(30, 8), (35, 8), (42, 4)])]
set_option maxHeartbeats 15000000 in theorem b1_comp_26 : ((m1S4RowOrbs ⟨26, by omega⟩).map fun (b, os) => (b, compressOrbs os)) = b1_clit_26 := by decide
set_option maxHeartbeats 15000000 in theorem b1_chk_26 : checkM1S4RowComp ⟨26, by omega⟩ b1_clit_26 = true := by decide
theorem b1_row_26 : checkM1S4Row ⟨26, by omega⟩ = true := by unfold checkM1S4Row; rw [b1_comp_26]; exact b1_chk_26

end GodelAscension.Cayley_AC_6_3_BlocksS4_S26
