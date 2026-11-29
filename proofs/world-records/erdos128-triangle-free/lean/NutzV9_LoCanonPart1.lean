/-
  Erdős #128 Pure Lean 4 Certificate: Pure-Kernel LO Canonical Table Check (Part 1: levels 0..5 + loExt6 rows 0..18).
-/

import NutzV9_Types
import NutzV9_LoCertData
import NutzV9_CanonFast

namespace NutzV9.LoCanon

open NutzV9 NutzV9.LoCertData NutzV9.Fast

set_option maxHeartbeats 8000000

def loM0 := loCanonMasks[0]!
def loM1 := loCanonMasks[1]!
def loM2 := loCanonMasks[2]!
def loM3 := loCanonMasks[3]!
def loM4 := loCanonMasks[4]!
def loM5 := loCanonMasks[5]!
def loM6 := loCanonMasks[6]!
def loM7 := loCanonMasks[7]!

def loT1 := buildNatTreeL 7 loM1.toList
def loT2 := buildNatTreeL 7 loM2.toList
def loT3 := buildNatTreeL 7 loM3.toList
def loT4 := buildNatTreeL 7 loM4.toList
def loT5 := buildNatTreeL 7 loM5.toList
def loT6 := buildNatTreeL 7 loM6.toList
def loT7 := buildNatTreeL 7 loM7.toList

theorem h_loExt0 : checkRowRange 0 false loM1.size loT1 loM0.toList loExt0.toList = true := rfl
theorem h_loExt1 : checkRowRange 1 false loM2.size loT2 loM1.toList loExt1.toList = true := rfl
theorem h_loExt2 : checkRowRange 2 false loM3.size loT3 loM2.toList loExt2.toList = true := rfl
theorem h_loExt3 : checkRowRange 3 false loM4.size loT4 loM3.toList loExt3.toList = true := rfl
theorem h_loExt4 : checkRowRange 4 false loM5.size loT5 loM4.toList loExt4.toList = true := rfl
theorem h_loExt5 : checkRowRange 5 false loM6.size loT6 loM5.toList loExt5.toList = true := rfl

-- First half of `loExt6` (rows 0..18 in 3 small chunks)
theorem h_loExt6_c0 : checkRowRange 6 false loM7.size loT7 (loM6.toList.take 6) (loExt6.toList.take 6) = true := rfl
theorem h_loExt6_c1 : checkRowRange 6 false loM7.size loT7 ((loM6.toList.drop 6).take 6) ((loExt6.toList.drop 6).take 6) = true := rfl
theorem h_loExt6_c2 : checkRowRange 6 false loM7.size loT7 ((loM6.toList.drop 12).take 7) ((loExt6.toList.drop 12).take 7) = true := rfl

end NutzV9.LoCanon
