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

namespace GodelAscension.Cayley_AC_6_3_BlocksF20_S0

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

def b0_clit_0 : List (Fin 37 × List (Nat × Nat)) := [(⟨0, by omega⟩, [(0, 1)]), (⟨1, by omega⟩, [(1, 20)]), (⟨2, by omega⟩, [(1, 20)]), (⟨3, by omega⟩, [(1, 20)]), (⟨4, by omega⟩, [(2, 20)]), (⟨5, by omega⟩, [(2, 20)]), (⟨6, by omega⟩, [(2, 20)]), (⟨7, by omega⟩, [(1, 20)]), (⟨8, by omega⟩, [(3, 20)]), (⟨9, by omega⟩, [(3, 20)]), (⟨10, by omega⟩, [(1, 5)]), (⟨11, by omega⟩, [(3, 20)]), (⟨12, by omega⟩, [(3, 20)]), (⟨13, by omega⟩, [(2, 20)]), (⟨14, by omega⟩, [(1, 5)]), (⟨15, by omega⟩, [(3, 20)]), (⟨16, by omega⟩, [(3, 20)]), (⟨17, by omega⟩, [(2, 20)]), (⟨18, by omega⟩, [(4, 10)]), (⟨19, by omega⟩, [(2, 20)]), (⟨20, by omega⟩, [(5, 20)]), (⟨21, by omega⟩, [(5, 20)]), (⟨22, by omega⟩, [(5, 20)]), (⟨23, by omega⟩, [(4, 5)]), (⟨24, by omega⟩, [(6, 20)]), (⟨25, by omega⟩, [(6, 20)]), (⟨26, by omega⟩, [(5, 20)]), (⟨27, by omega⟩, [(3, 4)]), (⟨28, by omega⟩, [(7, 20)]), (⟨29, by omega⟩, [(3, 20)]), (⟨30, by omega⟩, [(7, 20)]), (⟨31, by omega⟩, [(7, 20)]), (⟨32, by omega⟩, [(7, 20)]), (⟨33, by omega⟩, [(5, 5)]), (⟨34, by omega⟩, [(7, 20)]), (⟨35, by omega⟩, [(7, 20)]), (⟨36, by omega⟩, [(5, 5)])]
set_option maxHeartbeats 15000000 in theorem b0_comp_0 : ((m1F20RowOrbs ⟨0, by omega⟩).map fun (b, os) => (b, compressOrbs os)) = b0_clit_0 := by decide
set_option maxHeartbeats 15000000 in theorem b0_chk_0 : checkM1F20RowComp ⟨0, by omega⟩ b0_clit_0 = true := by decide
theorem b0_row_0 : checkM1F20Row ⟨0, by omega⟩ = true := by unfold checkM1F20Row; rw [b0_comp_0]; exact b0_chk_0
def b0_clit_1 : List (Fin 37 × List (Nat × Nat)) := [(⟨0, by omega⟩, [(1, 1)]), (⟨1, by omega⟩, [(41, 2), (12, 3), (20, 2), (17, 2), (9, 3), (1, 1)]), (⟨2, by omega⟩, [(21, 4), (9, 2), (17, 1), (10, 3), (20, 1), (12, 1)]), (⟨3, by omega⟩, [(21, 4), (10, 3), (9, 1), (17, 1), (20, 1), (12, 2)]), (⟨4, by omega⟩, [(29, 1), (27, 2), (16, 1), (36, 1), (37, 1), (8, 2), (11, 2), (33, 2), (32, 1), (15, 1), (13, 1)]), (⟨5, by omega⟩, [(37, 2), (33, 1), (11, 2), (15, 1), (27, 1), (36, 2), (32, 1), (8, 2), (29, 1), (16, 1), (13, 1)]), (⟨6, by omega⟩, [(32, 1), (37, 2), (36, 2), (11, 2), (19, 2), (16, 2), (29, 1), (15, 2), (8, 1)]), (⟨7, by omega⟩, [(21, 8), (10, 2), (17, 2), (9, 1), (20, 2), (12, 1)]), (⟨8, by omega⟩, [(30, 1), (40, 1), (22, 1), (11, 2), (25, 1), (20, 1), (37, 1), (27, 1), (8, 2), (26, 1), (31, 1), (10, 2), (15, 1), (23, 1), (16, 1)]), (⟨9, by omega⟩, [(37, 2), (10, 1), (25, 2), (30, 1), (12, 1), (16, 2), (40, 2), (26, 1), (11, 2), (15, 1), (22, 1), (8, 1), (9, 1)]), (⟨10, by omega⟩, [(20, 1), (41, 1), (17, 1), (9, 1)]), (⟨11, by omega⟩, [(27, 1), (40, 2), (12, 1), (15, 2), (8, 2), (10, 2), (37, 2), (22, 2), (20, 1), (31, 1), (23, 1), (9, 1), (11, 1)]), (⟨12, by omega⟩, [(26, 3), (30, 3), (9, 4), (23, 3), (20, 3), (12, 4)]), (⟨13, by omega⟩, [(33, 2), (29, 1), (27, 2), (8, 1), (32, 1), (16, 2), (15, 2), (11, 2), (19, 2)]), (⟨14, by omega⟩, [(41, 1), (12, 1), (20, 1), (17, 1)]), (⟨15, by omega⟩, [(31, 2), (8, 2), (20, 1), (27, 2), (40, 1), (37, 1), (11, 1), (10, 2), (12, 1), (25, 2), (16, 2), (23, 1), (9, 1)]), (⟨16, by omega⟩, [(26, 1), (27, 2), (11, 2), (16, 1), (31, 2), (22, 2), (15, 2), (30, 1), (12, 1), (8, 1), (25, 1), (10, 1), (9, 1)]), (⟨17, by omega⟩, [(36, 1), (32, 2), (19, 2), (29, 2), (27, 1), (37, 1), (33, 1), (8, 2), (13, 1)]), (⟨18, by omega⟩, [(38, 4), (26, 4)]), (⟨19, by omega⟩, [(33, 2), (29, 2), (37, 2), (36, 2), (15, 2), (32, 2), (27, 2), (19, 2), (16, 2), (13, 1)]), (⟨20, by omega⟩, [(42, 2), (39, 3), (33, 3), (21, 2), (28, 3), (36, 3), (19, 2), (14, 1)]), (⟨21, by omega⟩, [(29, 2), (21, 4), (28, 2), (19, 1), (35, 3), (39, 1), (36, 1), (33, 2), (24, 2), (13, 2)]), (⟨22, by omega⟩, [(36, 2), (35, 3), (29, 2), (24, 2), (21, 4), (33, 1), (39, 2), (28, 1), (19, 1), (13, 2)]), (⟨23, by omega⟩, [(26, 4), (14, 1)]), (⟨24, by omega⟩, [(32, 8), (34, 4), (18, 4), (17, 4)]), (⟨25, by omega⟩, [(34, 4), (38, 4), (41, 4), (17, 4), (18, 4)]), (⟨26, by omega⟩, [(33, 1), (35, 2), (39, 1), (21, 4), (29, 4), (19, 2), (24, 4), (36, 1), (28, 1)]), (⟨27, by omega⟩, [(23, 1), (26, 1), (30, 1), (20, 1)]), (⟨28, by omega⟩, [(35, 4), (40, 1), (24, 2), (34, 2), (25, 2), (22, 2), (39, 1), (28, 1), (31, 1)]), (⟨29, by omega⟩, [(26, 1), (31, 2), (37, 2), (40, 2), (15, 2), (30, 1), (27, 2), (25, 2), (16, 2), (22, 2), (20, 1), (23, 1)]), (⟨30, by omega⟩, [(34, 4), (30, 4), (18, 4), (23, 4)]), (⟨31, by omega⟩, [(31, 3), (28, 3), (42, 2), (23, 2), (39, 1), (40, 1), (24, 2), (18, 2)]), (⟨32, by omega⟩, [(39, 3), (40, 3), (23, 2), (31, 1), (42, 2), (28, 1), (18, 2), (24, 2)]), (⟨33, by omega⟩, [(28, 1), (33, 1), (21, 1), (42, 1), (19, 1)]), (⟨34, by omega⟩, [(35, 2), (28, 2), (34, 1), (22, 3), (31, 2), (30, 2), (24, 1), (40, 1), (39, 1), (25, 3)]), (⟨35, by omega⟩, [(30, 2), (39, 2), (31, 1), (25, 3), (28, 1), (35, 2), (40, 2), (34, 1), (24, 1), (22, 3)]), (⟨36, by omega⟩, [(36, 1), (42, 1), (39, 1), (21, 1), (19, 1)])]
set_option maxHeartbeats 15000000 in theorem b0_comp_1 : ((m1F20RowOrbs ⟨1, by omega⟩).map fun (b, os) => (b, compressOrbs os)) = b0_clit_1 := by decide
set_option maxHeartbeats 15000000 in theorem b0_chk_1 : checkM1F20RowComp ⟨1, by omega⟩ b0_clit_1 = true := by decide
theorem b0_row_1 : checkM1F20Row ⟨1, by omega⟩ = true := by unfold checkM1F20Row; rw [b0_comp_1]; exact b0_chk_1

end GodelAscension.Cayley_AC_6_3_BlocksF20_S0
