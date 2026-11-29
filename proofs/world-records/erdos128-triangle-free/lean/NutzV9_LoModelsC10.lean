import NutzV9_LoCertData
import NutzV9_LoEval
namespace NutzV9.LoModelsC10
open NutzV9.LoCertData NutzV9.LoEval
set_option maxHeartbeats 16000000
private theorem all_s {α : Type} (p : α → Bool) (xs : List α) (k : Nat)
    (h1 : (xs.take k).all p = true) (h2 : (xs.drop k).all p = true) : xs.all p = true := by
  rw [← List.take_append_drop k xs, List.all_append, Bool.and_eq_true]; exact ⟨h1, h2⟩
private theorem m0 : ((loCanonMasks[7]!.toList.drop 90).take 1).all loModelNeg = true := rfl
private theorem m1 : ((loCanonMasks[7]!.toList.drop 91).take 1).all loModelNeg = true := rfl
private theorem m2 : ((loCanonMasks[7]!.toList.drop 92).take 1).all loModelNeg = true := rfl
private theorem m3 : ((loCanonMasks[7]!.toList.drop 93).take 1).all loModelNeg = true := rfl
private theorem m4 : ((loCanonMasks[7]!.toList.drop 94).take 1).all loModelNeg = true := rfl
private theorem m5 : ((loCanonMasks[7]!.toList.drop 95).take 1).all loModelNeg = true := rfl
private theorem m6 : ((loCanonMasks[7]!.toList.drop 96).take 1).all loModelNeg = true := rfl
private theorem m7 : ((loCanonMasks[7]!.toList.drop 97).take 1).all loModelNeg = true := rfl
private theorem m8 : ((loCanonMasks[7]!.toList.drop 98).take 1).all loModelNeg = true := rfl
theorem lo_neg_c10 : ((loCanonMasks[7]!.toList.drop 90).take 9).all loModelNeg = true := by
  have s7 : (((loCanonMasks[7]!.toList.drop 90).take 9).drop 7).all loModelNeg = true := all_s loModelNeg _ 1 (by simpa [List.drop_take, List.drop_drop, List.take_take] using m7) (by simpa [List.drop_take, List.drop_drop, List.take_take] using m8)
  have s6 : (((loCanonMasks[7]!.toList.drop 90).take 9).drop 6).all loModelNeg = true := all_s loModelNeg _ 1 (by simpa [List.drop_take, List.drop_drop, List.take_take] using m6) (by simpa [List.drop_drop] using s7)
  have s5 : (((loCanonMasks[7]!.toList.drop 90).take 9).drop 5).all loModelNeg = true := all_s loModelNeg _ 1 (by simpa [List.drop_take, List.drop_drop, List.take_take] using m5) (by simpa [List.drop_drop] using s6)
  have s4 : (((loCanonMasks[7]!.toList.drop 90).take 9).drop 4).all loModelNeg = true := all_s loModelNeg _ 1 (by simpa [List.drop_take, List.drop_drop, List.take_take] using m4) (by simpa [List.drop_drop] using s5)
  have s3 : (((loCanonMasks[7]!.toList.drop 90).take 9).drop 3).all loModelNeg = true := all_s loModelNeg _ 1 (by simpa [List.drop_take, List.drop_drop, List.take_take] using m3) (by simpa [List.drop_drop] using s4)
  have s2 : (((loCanonMasks[7]!.toList.drop 90).take 9).drop 2).all loModelNeg = true := all_s loModelNeg _ 1 (by simpa [List.drop_take, List.drop_drop, List.take_take] using m2) (by simpa [List.drop_drop] using s3)
  have s1 : (((loCanonMasks[7]!.toList.drop 90).take 9).drop 1).all loModelNeg = true := all_s loModelNeg _ 1 (by simpa [List.drop_take, List.drop_drop, List.take_take] using m1) (by simpa [List.drop_drop] using s2)
  exact all_s loModelNeg _ 1 (by simpa [List.take_take] using m0) s1
end NutzV9.LoModelsC10
