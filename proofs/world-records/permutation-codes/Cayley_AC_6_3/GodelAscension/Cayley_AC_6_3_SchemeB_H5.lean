import GodelAscension.CoreKernel
import GodelAscension.FiniteGroupCodeBridge
import GodelAscension.Cayley_AC_6_4_Group
import GodelAscension.Cayley_AC_6_3_SchemeA_Base
import GodelAscension.Cayley_AC_6_3_SchemeB_H5a
import GodelAscension.Cayley_AC_6_3_SchemeB_H5b
import GodelAscension.Cayley_AC_6_3_SchemeB_H5c

namespace GodelAscension.Cayley_AC_6_3_SchemeB_H5

open GodelAscension.CoreKernel
open GodelAscension.FiniteGroupCodeBridge
open GodelAscension.Cayley_AC_6_4_Group
open GodelAscension.Cayley_AC_6_3_SchemeA_Base
open GodelAscension.Cayley_AC_6_3_SchemeB_H5a
open GodelAscension.Cayley_AC_6_3_SchemeB_H5b
open GodelAscension.Cayley_AC_6_3_SchemeB_H5c

theorem hist3_k5 : histFin720_112 (redPairOrb3Raw ⟨5, by omega⟩) = redFiber3List ⟨5, by omega⟩ := by
  unfold histFin720_112
  have hsplit : List.finRange 720 = (List.finRange 720).take 240 ++ (((List.finRange 720).drop 240).take 240 ++ ((List.finRange 720).drop 240).drop 240) := by
    rw [List.take_append_drop, List.take_append_drop]
  rw [hsplit, List.foldl_append, hist3_k5_c0, List.foldl_append, hist3_k5_c1, hist3_k5_c2]

end GodelAscension.Cayley_AC_6_3_SchemeB_H5
