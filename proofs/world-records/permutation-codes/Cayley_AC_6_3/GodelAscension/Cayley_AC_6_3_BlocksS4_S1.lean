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

namespace GodelAscension.Cayley_AC_6_3_BlocksS4_S1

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

def b1_clit_1 : List (Fin 38 × List (Nat × Nat)) := [(⟨0, by omega⟩, [(1, 1)]), (⟨1, by omega⟩, [(20, 2), (1, 1)]), (⟨2, by omega⟩, [(10, 4), (12, 2), (17, 2), (9, 2)]), (⟨3, by omega⟩, [(21, 2), (9, 2), (12, 2)]), (⟨4, by omega⟩, [(27, 2), (37, 2)]), (⟨5, by omega⟩, [(36, 2), (33, 2), (8, 4), (13, 2)]), (⟨6, by omega⟩, [(16, 2), (15, 2)]), (⟨7, by omega⟩, [(21, 6), (41, 2), (10, 2), (17, 2), (12, 2), (20, 2), (9, 2)]), (⟨8, by omega⟩, [(27, 2), (37, 2), (9, 2), (16, 2), (20, 4), (12, 2), (10, 2), (15, 2)]), (⟨9, by omega⟩, [(40, 2), (31, 2), (12, 2), (11, 6), (23, 4), (25, 2), (8, 2), (22, 2), (9, 2)]), (⟨10, by omega⟩, [(41, 2), (21, 6), (9, 2), (20, 2), (10, 2), (12, 2), (17, 2)]), (⟨11, by omega⟩, [(33, 2), (32, 2), (37, 2), (29, 2), (8, 2), (11, 4), (16, 2), (19, 2)]), (⟨12, by omega⟩, [(26, 4), (27, 2), (37, 2), (8, 6), (12, 2), (22, 2), (25, 2), (9, 2)]), (⟨13, by omega⟩, [(31, 2), (30, 4), (9, 2), (10, 6), (16, 2), (15, 2), (40, 2), (11, 2), (12, 2)]), (⟨14, by omega⟩, [(29, 2), (27, 2), (11, 4), (19, 2), (15, 2), (32, 2), (36, 2), (8, 2)]), (⟨15, by omega⟩, [(26, 2)]), (⟨16, by omega⟩, [(29, 2), (36, 2), (15, 2), (32, 2), (27, 2), (13, 1)]), (⟨17, by omega⟩, [(21, 6), (36, 2), (33, 2), (13, 1)]), (⟨18, by omega⟩, [(39, 2), (35, 4), (19, 2), (28, 2), (14, 1), (13, 1)]), (⟨19, by omega⟩, [(37, 2), (32, 2), (16, 2), (33, 2), (29, 2), (13, 1)]), (⟨20, by omega⟩, [(26, 6), (38, 4), (14, 1)]), (⟨21, by omega⟩, [(29, 2), (36, 2), (33, 2), (28, 2), (39, 2), (13, 2)]), (⟨22, by omega⟩, [(33, 2), (37, 2), (19, 2), (16, 2)]), (⟨23, by omega⟩, [(32, 2), (41, 2), (17, 4)]), (⟨24, by omega⟩, [(38, 2), (32, 2), (18, 4)]), (⟨25, by omega⟩, [(36, 2), (27, 2), (15, 2), (19, 2)]), (⟨26, by omega⟩, [(21, 2), (17, 2), (20, 2)]), (⟨27, by omega⟩, [(29, 2), (19, 2), (21, 2)]), (⟨28, by omega⟩, [(26, 2), (31, 2), (37, 2), (40, 2), (15, 2), (23, 2), (30, 2), (27, 2), (25, 2), (16, 2), (22, 2), (20, 2)]), (⟨29, by omega⟩, [(30, 2), (40, 2), (22, 2), (31, 2), (25, 2), (23, 2)]), (⟨30, by omega⟩, [(39, 2), (42, 2), (30, 2), (34, 4), (25, 2), (24, 6), (28, 2), (18, 2), (22, 2)]), (⟨31, by omega⟩, [(37, 2), (40, 2), (27, 2), (30, 2), (20, 2), (22, 2), (31, 2), (26, 2), (23, 2), (15, 2), (25, 2), (16, 2)]), (⟨32, by omega⟩, [(33, 2), (35, 2), (39, 2), (36, 2), (28, 2), (21, 4), (29, 2), (42, 2), (19, 2), (24, 4)]), (⟨33, by omega⟩, [(28, 4), (39, 4), (35, 2), (18, 4), (25, 2), (22, 2)]), (⟨34, by omega⟩, [(31, 4), (34, 4), (40, 4), (22, 2), (23, 4), (35, 2), (42, 2), (25, 2)]), (⟨35, by omega⟩, [(21, 4), (28, 2), (42, 2), (29, 2), (24, 4), (35, 2), (33, 2), (39, 2), (36, 2), (19, 2)]), (⟨36, by omega⟩, [(34, 8), (32, 4), (41, 2), (18, 4), (17, 4), (38, 2)]), (⟨37, by omega⟩, [(30, 4), (35, 4), (40, 2), (28, 2), (18, 2), (31, 2), (39, 2), (24, 2), (23, 2)])]
set_option maxHeartbeats 15000000 in theorem b1_comp_1 : ((m1S4RowOrbs ⟨1, by omega⟩).map fun (b, os) => (b, compressOrbs os)) = b1_clit_1 := by decide
set_option maxHeartbeats 15000000 in theorem b1_chk_1 : checkM1S4RowComp ⟨1, by omega⟩ b1_clit_1 = true := by decide
theorem b1_row_1 : checkM1S4Row ⟨1, by omega⟩ = true := by unfold checkM1S4Row; rw [b1_comp_1]; exact b1_chk_1

end GodelAscension.Cayley_AC_6_3_BlocksS4_S1
