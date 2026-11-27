import GodelAscension.CoreKernel
import GodelAscension.FiniteGroupCodeBridge
import GodelAscension.Cayley_AC_6_4_Group
import GodelAscension.Cayley_AC_6_3_SchemeA_Base
import GodelAscension.Cayley_AC_6_3_SchemeB_H6a
import GodelAscension.Cayley_AC_6_3_SchemeB_H6b
import GodelAscension.Cayley_AC_6_3_SchemeB_H6c

namespace GodelAscension.Cayley_AC_6_3_SchemeB_H6

open GodelAscension.CoreKernel
open GodelAscension.FiniteGroupCodeBridge
open GodelAscension.Cayley_AC_6_4_Group
open GodelAscension.Cayley_AC_6_3_SchemeA_Base
open GodelAscension.Cayley_AC_6_3_SchemeB_H6a
open GodelAscension.Cayley_AC_6_3_SchemeB_H6b
open GodelAscension.Cayley_AC_6_3_SchemeB_H6c

theorem hist3_k6 : histFin720_112 (redPairOrb3Raw ⟨6, by omega⟩) = redFiber3List ⟨6, by omega⟩ := by
  unfold histFin720_112
  have hsplit : List.finRange 720 = (List.finRange 720).take 240 ++ (((List.finRange 720).drop 240).take 240 ++ ((List.finRange 720).drop 240).drop 240) := by
    rw [List.take_append_drop, List.take_append_drop]
  rw [hsplit, List.foldl_append, hist3_k6_c0, List.foldl_append, hist3_k6_c1, hist3_k6_c2]

end GodelAscension.Cayley_AC_6_3_SchemeB_H6
