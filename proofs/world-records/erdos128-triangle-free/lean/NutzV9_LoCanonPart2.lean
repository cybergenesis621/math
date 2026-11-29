/-
  Erdős #128 Pure Lean 4 Certificate: Pure-Kernel LO Canonical Table Check (Part 2: loExt6 rows 19..37).
-/

import NutzV9_Types
import NutzV9_LoCertData
import NutzV9_CanonFast

namespace NutzV9.LoCanonPart2

open NutzV9 NutzV9.LoCertData NutzV9.Fast

set_option maxHeartbeats 8000000

def loM6_p2 := loCanonMasks[6]!
def loM7_p2 := loCanonMasks[7]!
def loT7_p2 := buildNatTreeL 7 loM7_p2.toList

theorem h_loExt6_c3 : checkRowRange 6 false loM7_p2.size loT7_p2 ((loM6_p2.toList.drop 19).take 6) ((loExt6.toList.drop 19).take 6) = true := rfl
theorem h_loExt6_c4 : checkRowRange 6 false loM7_p2.size loT7_p2 ((loM6_p2.toList.drop 25).take 6) ((loExt6.toList.drop 25).take 6) = true := rfl
theorem h_loExt6_c5 : checkRowRange 6 false loM7_p2.size loT7_p2 (loM6_p2.toList.drop 31) (loExt6.toList.drop 31) = true := rfl

end NutzV9.LoCanonPart2
