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

namespace GodelAscension.Cayley_AC_6_3_BlocksS4_S20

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

def b1_clit_20 : List (Fin 38 × List (Nat × Nat)) := [(⟨0, by omega⟩, [(4, 1)]), (⟨1, by omega⟩, [(26, 6), (38, 4), (14, 1)]), (⟨2, by omega⟩, [(38, 4), (26, 6), (14, 1)]), (⟨3, by omega⟩, [(38, 2), (26, 8)]), (⟨4, by omega⟩, [(68, 6), (45, 4)]), (⟨5, by omega⟩, [(68, 6), (45, 4)]), (⟨6, by omega⟩, [(68, 4), (45, 4)]), (⟨7, by omega⟩, [(38, 6), (14, 2), (26, 12)]), (⟨8, by omega⟩, [(75, 10), (45, 8), (26, 6)]), (⟨9, by omega⟩, [(75, 10), (45, 8), (26, 6)]), (⟨10, by omega⟩, [(14, 2), (38, 6), (26, 12)]), (⟨11, by omega⟩, [(68, 8), (45, 10)]), (⟨12, by omega⟩, [(45, 8), (75, 6), (26, 10)]), (⟨13, by omega⟩, [(75, 6), (45, 8), (26, 10)]), (⟨14, by omega⟩, [(45, 10), (68, 8)]), (⟨15, by omega⟩, [(97, 2)]), (⟨16, by omega⟩, [(45, 6), (68, 4)]), (⟨17, by omega⟩, [(98, 4), (68, 6), (14, 1)]), (⟨18, by omega⟩, [(68, 6), (98, 4), (14, 1)]), (⟨19, by omega⟩, [(68, 4), (45, 6)]), (⟨20, by omega⟩, [(97, 6), (4, 1)]), (⟨21, by omega⟩, [(98, 2), (68, 8)]), (⟨22, by omega⟩, [(68, 4), (45, 2)]), (⟨23, by omega⟩, [(97, 2), (96, 2), (38, 4)]), (⟨24, by omega⟩, [(96, 2), (97, 2), (38, 4)]), (⟨25, by omega⟩, [(68, 4), (45, 2)]), (⟨26, by omega⟩, [(38, 2), (26, 4)]), (⟨27, by omega⟩, [(98, 2), (68, 4)]), (⟨28, by omega⟩, [(45, 8), (75, 8), (26, 8)]), (⟨29, by omega⟩, [(98, 6), (96, 2), (75, 10)]), (⟨30, by omega⟩, [(75, 10), (96, 2), (98, 6)]), (⟨31, by omega⟩, [(75, 8), (45, 8), (26, 8)]), (⟨32, by omega⟩, [(68, 12), (98, 6), (14, 2)]), (⟨33, by omega⟩, [(98, 4), (75, 8), (96, 2)]), (⟨34, by omega⟩, [(75, 8), (98, 4), (96, 2)]), (⟨35, by omega⟩, [(98, 6), (68, 12), (14, 2)]), (⟨36, by omega⟩, [(38, 16), (97, 4), (96, 4)]), (⟨37, by omega⟩, [(98, 4), (75, 12)])]
set_option maxHeartbeats 15000000 in theorem b1_comp_20 : ((m1S4RowOrbs ⟨20, by omega⟩).map fun (b, os) => (b, compressOrbs os)) = b1_clit_20 := by decide
set_option maxHeartbeats 15000000 in theorem b1_chk_20 : checkM1S4RowComp ⟨20, by omega⟩ b1_clit_20 = true := by decide
theorem b1_row_20 : checkM1S4Row ⟨20, by omega⟩ = true := by unfold checkM1S4Row; rw [b1_comp_20]; exact b1_chk_20

end GodelAscension.Cayley_AC_6_3_BlocksS4_S20
