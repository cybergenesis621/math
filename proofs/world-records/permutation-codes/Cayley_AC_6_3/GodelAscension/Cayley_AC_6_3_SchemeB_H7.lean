import GodelAscension.CoreKernel
import GodelAscension.FiniteGroupCodeBridge
import GodelAscension.Cayley_AC_6_4_Group
import GodelAscension.Cayley_AC_6_3_SchemeA_Base
import GodelAscension.Cayley_AC_6_3_SchemeB_H7a
import GodelAscension.Cayley_AC_6_3_SchemeB_H7b
import GodelAscension.Cayley_AC_6_3_SchemeB_H7c

namespace GodelAscension.Cayley_AC_6_3_SchemeB_H7

open GodelAscension.CoreKernel
open GodelAscension.FiniteGroupCodeBridge
open GodelAscension.Cayley_AC_6_4_Group
open GodelAscension.Cayley_AC_6_3_SchemeA_Base
open GodelAscension.Cayley_AC_6_3_SchemeB_H7a
open GodelAscension.Cayley_AC_6_3_SchemeB_H7b
open GodelAscension.Cayley_AC_6_3_SchemeB_H7c

theorem hist3_k7 : histFin720_112 (redPairOrb3Raw ⟨7, by omega⟩) = redFiber3List ⟨7, by omega⟩ := by
  unfold histFin720_112
  have hsplit : List.finRange 720 = (List.finRange 720).take 240 ++ (((List.finRange 720).drop 240).take 240 ++ ((List.finRange 720).drop 240).drop 240) := by
    rw [List.take_append_drop, List.take_append_drop]
  rw [hsplit, List.foldl_append, hist3_k7_c0, List.foldl_append, hist3_k7_c1, hist3_k7_c2]

end GodelAscension.Cayley_AC_6_3_SchemeB_H7
