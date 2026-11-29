/-
  Erdős #128 Pure Lean 4 Certificate: Pure-Kernel HI Model Check (Part 1: models 0..55 of 111).
-/
import NutzV9_HiCertData
import NutzV9_HiEval

namespace NutzV9.HiModels
open NutzV9.HiCertData NutzV9.HiEval

set_option maxHeartbeats 32000000

theorem hi_neg_c0 : (hiCanonMasks[6]!.toList.take 19).all hiModelNeg = true := rfl
theorem hi_neg_c1 : ((hiCanonMasks[6]!.toList.drop 19).take 19).all hiModelNeg = true := rfl
theorem hi_neg_c2 : ((hiCanonMasks[6]!.toList.drop 38).take 18).all hiModelNeg = true := rfl

end NutzV9.HiModels
