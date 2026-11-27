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

namespace GodelAscension.Cayley_AC_6_3_BlocksS4_S10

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

def b1_clit_10 : List (Fin 38 × List (Nat × Nat)) := [(⟨0, by omega⟩, [(1, 1)]), (⟨1, by omega⟩, [(17, 1), (21, 3), (20, 1), (41, 1), (12, 1), (9, 1), (10, 1)]), (⟨2, by omega⟩, [(21, 3), (41, 1), (20, 1), (17, 1), (9, 1), (10, 1), (12, 1)]), (⟨3, by omega⟩, [(20, 2), (21, 2), (17, 2), (12, 1), (10, 1), (9, 1)]), (⟨4, by omega⟩, [(19, 1), (16, 1), (15, 1), (27, 1), (29, 1), (37, 1), (36, 1), (32, 1), (33, 1), (11, 1)]), (⟨5, by omega⟩, [(19, 1), (16, 1), (15, 1), (36, 1), (32, 1), (33, 1), (27, 1), (29, 1), (37, 1), (11, 1)]), (⟨6, by omega⟩, [(33, 1), (32, 1), (37, 1), (36, 1), (29, 1), (27, 1), (8, 1)]), (⟨7, by omega⟩, [(21, 8), (20, 4), (17, 4), (41, 2), (10, 1), (9, 1), (12, 1)]), (⟨8, by omega⟩, [(16, 1), (20, 1), (15, 1), (23, 1), (25, 1), (22, 1), (30, 2), (31, 2), (26, 2), (27, 2), (40, 2), (37, 2), (10, 1), (11, 1), (9, 1), (8, 1), (12, 1)]), (⟨9, by omega⟩, [(26, 2), (27, 2), (37, 2), (31, 2), (30, 2), (40, 2), (22, 1), (25, 1), (23, 1), (20, 1), (15, 1), (16, 1), (9, 1), (11, 1), (8, 1), (12, 1), (10, 1)]), (⟨10, by omega⟩, [(10, 3), (12, 3), (9, 3), (1, 1)]), (⟨11, by omega⟩, [(32, 1), (36, 1), (29, 1), (27, 1), (33, 1), (37, 1), (16, 4), (15, 4), (19, 4), (11, 2)]), (⟨12, by omega⟩, [(25, 2), (22, 2), (16, 2), (20, 2), (23, 2), (15, 2), (40, 1), (30, 1), (31, 1), (27, 1), (26, 1), (37, 1), (11, 1), (12, 1), (8, 1), (9, 1), (10, 1)]), (⟨13, by omega⟩, [(27, 1), (37, 1), (26, 1), (40, 1), (30, 1), (31, 1), (22, 2), (23, 2), (15, 2), (16, 2), (25, 2), (20, 2), (8, 1), (11, 1), (12, 1), (10, 1), (9, 1)]), (⟨14, by omega⟩, [(33, 2), (32, 2), (36, 2), (29, 2), (37, 2), (27, 2), (13, 3), (8, 3)]), (⟨15, by omega⟩, [(26, 2), (38, 1)]), (⟨16, by omega⟩, [(19, 2), (15, 2), (16, 2), (33, 1), (37, 1), (29, 1), (32, 1), (36, 1), (27, 1)]), (⟨17, by omega⟩, [(24, 1), (19, 1), (21, 2), (28, 1), (29, 2), (39, 1), (42, 1), (36, 1), (35, 1), (33, 1)]), (⟨18, by omega⟩, [(42, 1), (29, 2), (35, 1), (36, 1), (21, 2), (28, 1), (24, 1), (33, 1), (19, 1), (39, 1)]), (⟨19, by omega⟩, [(11, 2), (8, 3)]), (⟨20, by omega⟩, [(26, 6), (38, 3), (14, 1)]), (⟨21, by omega⟩, [(21, 3), (24, 2), (19, 2), (39, 1), (33, 1), (35, 1), (28, 1), (36, 1)]), (⟨22, by omega⟩, [(13, 1), (36, 1), (29, 1), (27, 1), (33, 1), (32, 1), (37, 1)]), (⟨23, by omega⟩, [(18, 1), (17, 1), (32, 2), (34, 2), (41, 1), (38, 1)]), (⟨24, by omega⟩, [(18, 1), (17, 1), (38, 1), (34, 2), (32, 2), (41, 1)]), (⟨25, by omega⟩, [(8, 1), (11, 2)]), (⟨26, by omega⟩, [(10, 1), (12, 1), (9, 1)]), (⟨27, by omega⟩, [(33, 1), (35, 1), (39, 1), (36, 1), (28, 1), (21, 1)]), (⟨28, by omega⟩, [(25, 2), (22, 2), (20, 2), (15, 2), (16, 2), (23, 2), (26, 2), (37, 2), (40, 2), (31, 2), (30, 2), (27, 2)]), (⟨29, by omega⟩, [(18, 1), (22, 1), (25, 1), (23, 1), (24, 1), (34, 2), (35, 2), (31, 2), (30, 2), (28, 2), (40, 2), (42, 1), (39, 2)]), (⟨30, by omega⟩, [(39, 2), (28, 2), (31, 2), (40, 2), (34, 2), (24, 1), (23, 1), (30, 2), (22, 1), (35, 2), (25, 1), (42, 1), (18, 1)]), (⟨31, by omega⟩, [(8, 4), (9, 4), (12, 4), (10, 4), (11, 4)]), (⟨32, by omega⟩, [(36, 1), (35, 1), (28, 1), (39, 1), (33, 1), (21, 5), (19, 4), (24, 4), (29, 4), (42, 2)]), (⟨33, by omega⟩, [(23, 2), (24, 2), (22, 2), (18, 2), (25, 2), (42, 1), (39, 1), (35, 2), (31, 1), (34, 1), (30, 2), (28, 1), (40, 1)]), (⟨34, by omega⟩, [(30, 2), (35, 2), (42, 1), (22, 2), (24, 2), (18, 2), (25, 2), (23, 2), (40, 1), (31, 1), (28, 1), (39, 1), (34, 1)]), (⟨35, by omega⟩, [(33, 3), (35, 3), (36, 3), (21, 3), (39, 3), (28, 3), (13, 4), (14, 1)]), (⟨36, by omega⟩, [(38, 2), (34, 4), (32, 4), (41, 2), (18, 6), (17, 6)]), (⟨37, by omega⟩, [(28, 2), (39, 2), (40, 2), (34, 2), (31, 2), (24, 2), (18, 2), (23, 2), (22, 2), (25, 2)])]
set_option maxHeartbeats 15000000 in theorem b1_comp_10 : ((m1S4RowOrbs ⟨10, by omega⟩).map fun (b, os) => (b, compressOrbs os)) = b1_clit_10 := by decide
set_option maxHeartbeats 15000000 in theorem b1_chk_10 : checkM1S4RowComp ⟨10, by omega⟩ b1_clit_10 = true := by decide
theorem b1_row_10 : checkM1S4Row ⟨10, by omega⟩ = true := by unfold checkM1S4Row; rw [b1_comp_10]; exact b1_chk_10

end GodelAscension.Cayley_AC_6_3_BlocksS4_S10
