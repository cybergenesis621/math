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

namespace GodelAscension.Cayley_AC_6_3_BlocksS4_S3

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

def b1_clit_3 : List (Fin 38 × List (Nat × Nat)) := [(⟨0, by omega⟩, [(1, 1)]), (⟨1, by omega⟩, [(9, 2), (21, 2), (12, 2)]), (⟨2, by omega⟩, [(9, 2), (21, 2), (12, 2)]), (⟨3, by omega⟩, [(41, 2), (10, 4), (1, 1)]), (⟨4, by omega⟩, [(32, 2), (29, 2), (11, 2), (8, 2), (13, 1)]), (⟨5, by omega⟩, [(29, 2), (32, 2), (11, 2), (8, 2), (13, 1)]), (⟨6, by omega⟩, [(11, 4), (19, 4)]), (⟨7, by omega⟩, [(21, 4), (12, 2), (20, 4), (17, 4), (10, 2), (9, 2)]), (⟨8, by omega⟩, [(30, 2), (26, 2), (10, 4), (8, 4), (22, 2), (15, 2), (12, 2), (25, 2), (9, 2), (16, 2)]), (⟨9, by omega⟩, [(26, 2), (30, 2), (8, 4), (10, 4), (15, 2), (22, 2), (9, 2), (16, 2), (12, 2), (25, 2)]), (⟨10, by omega⟩, [(21, 4), (12, 2), (17, 4), (20, 4), (9, 2), (10, 2)]), (⟨11, by omega⟩, [(37, 2), (36, 2), (33, 2), (27, 2), (8, 2), (15, 2), (16, 2)]), (⟨12, by omega⟩, [(40, 2), (37, 2), (31, 2), (27, 2), (12, 2), (9, 2), (11, 4), (23, 2), (20, 2)]), (⟨13, by omega⟩, [(37, 2), (40, 2), (11, 4), (20, 2), (23, 2), (27, 2), (31, 2), (9, 2), (12, 2)]), (⟨14, by omega⟩, [(36, 2), (37, 2), (16, 2), (15, 2), (27, 2), (33, 2), (8, 2)]), (⟨15, by omega⟩, [(38, 2), (14, 1)]), (⟨16, by omega⟩, [(33, 2), (27, 2), (19, 2), (37, 2), (36, 2), (13, 1)]), (⟨17, by omega⟩, [(33, 2), (28, 2), (24, 2), (36, 2), (39, 2), (13, 2)]), (⟨18, by omega⟩, [(28, 2), (33, 2), (24, 2), (39, 2), (36, 2), (13, 2)]), (⟨19, by omega⟩, [(27, 2), (33, 2), (19, 2), (36, 2), (37, 2), (13, 1)]), (⟨20, by omega⟩, [(38, 2), (26, 8)]), (⟨21, by omega⟩, [(42, 2), (21, 4), (35, 4), (14, 1)]), (⟨22, by omega⟩, [(29, 2), (32, 2), (15, 2), (16, 2)]), (⟨23, by omega⟩, [(34, 4), (17, 2), (18, 2)]), (⟨24, by omega⟩, [(34, 4), (18, 2), (17, 2)]), (⟨25, by omega⟩, [(32, 2), (29, 2), (16, 2), (15, 2)]), (⟨26, by omega⟩, [(41, 2), (21, 4)]), (⟨27, by omega⟩, [(42, 2), (24, 4)]), (⟨28, by omega⟩, [(31, 2), (26, 2), (30, 2), (27, 2), (25, 2), (16, 2), (37, 2), (40, 2), (15, 2), (23, 2), (20, 2), (22, 2)]), (⟨29, by omega⟩, [(31, 2), (35, 4), (28, 2), (23, 4), (18, 4), (40, 2), (39, 2), (25, 2), (22, 2)]), (⟨30, by omega⟩, [(28, 2), (35, 4), (31, 2), (18, 4), (23, 4), (39, 2), (40, 2), (22, 2), (25, 2)]), (⟨31, by omega⟩, [(27, 2), (30, 2), (26, 2), (31, 2), (16, 2), (25, 2), (40, 2), (37, 2), (22, 2), (20, 2), (23, 2), (15, 2)]), (⟨32, by omega⟩, [(39, 2), (36, 2), (33, 2), (35, 2), (21, 6), (28, 2), (29, 4), (19, 4)]), (⟨33, by omega⟩, [(40, 2), (39, 2), (31, 2), (30, 4), (28, 2), (34, 2), (24, 4)]), (⟨34, by omega⟩, [(39, 2), (40, 2), (34, 2), (24, 4), (28, 2), (30, 4), (31, 2)]), (⟨35, by omega⟩, [(36, 2), (39, 2), (29, 4), (19, 4), (21, 6), (28, 2), (35, 2), (33, 2)]), (⟨36, by omega⟩, [(38, 4), (41, 4), (32, 8), (17, 4), (18, 4)]), (⟨37, by omega⟩, [(42, 4), (34, 4), (25, 4), (22, 4)])]
set_option maxHeartbeats 15000000 in theorem b1_comp_3 : ((m1S4RowOrbs ⟨3, by omega⟩).map fun (b, os) => (b, compressOrbs os)) = b1_clit_3 := by decide
set_option maxHeartbeats 15000000 in theorem b1_chk_3 : checkM1S4RowComp ⟨3, by omega⟩ b1_clit_3 = true := by decide
theorem b1_row_3 : checkM1S4Row ⟨3, by omega⟩ = true := by unfold checkM1S4Row; rw [b1_comp_3]; exact b1_chk_3

end GodelAscension.Cayley_AC_6_3_BlocksS4_S3
