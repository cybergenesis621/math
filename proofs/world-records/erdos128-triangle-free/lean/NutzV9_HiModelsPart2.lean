/-
  Erdős #128 Pure Lean 4 Certificate: Pure-Kernel HI Model Check (Part 2: models 56..110 of 111).
-/
import NutzV9_HiCertData
import NutzV9_HiEval

namespace NutzV9.HiModelsPart2
open NutzV9.HiCertData NutzV9.HiEval

set_option maxHeartbeats 32000000

theorem hi_neg_c3 : ((hiCanonMasks[6]!.toList.drop 56).take 19).all hiModelNeg = true := rfl
theorem hi_neg_c4 : ((hiCanonMasks[6]!.toList.drop 75).take 18).all hiModelNeg = true := rfl
theorem hi_neg_c5 : (hiCanonMasks[6]!.toList.drop 93).all hiModelNeg = true := rfl

end NutzV9.HiModelsPart2
