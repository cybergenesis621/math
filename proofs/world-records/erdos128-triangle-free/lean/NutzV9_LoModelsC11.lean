import NutzV9_LoCertData
import NutzV9_LoEval
namespace NutzV9.LoModelsC11
open NutzV9.LoCertData NutzV9.LoEval
set_option maxHeartbeats 16000000
private theorem all_s {α : Type} (p : α → Bool) (xs : List α) (k : Nat)
    (h1 : (xs.take k).all p = true) (h2 : (xs.drop k).all p = true) : xs.all p = true := by
  rw [← List.take_append_drop k xs, List.all_append, Bool.and_eq_true]; exact ⟨h1, h2⟩
private theorem m0 : ((loCanonMasks[7]!.toList.drop 99).take 1).all loModelNeg = true := rfl
private theorem m1 : ((loCanonMasks[7]!.toList.drop 100).take 1).all loModelNeg = true := rfl
private theorem m2 : ((loCanonMasks[7]!.toList.drop 101).take 1).all loModelNeg = true := rfl
private theorem m3 : ((loCanonMasks[7]!.toList.drop 102).take 1).all loModelNeg = true := rfl
private theorem m4 : ((loCanonMasks[7]!.toList.drop 103).take 1).all loModelNeg = true := rfl
private theorem m5 : ((loCanonMasks[7]!.toList.drop 104).take 1).all loModelNeg = true := rfl
private theorem m6 : ((loCanonMasks[7]!.toList.drop 105).take 1).all loModelNeg = true := rfl
private theorem m7 : (loCanonMasks[7]!.toList.drop 106).all loModelNeg = true := rfl
theorem lo_neg_c11 : (loCanonMasks[7]!.toList.drop 99).all loModelNeg = true := by
  have s6 : (loCanonMasks[7]!.toList.drop 105).all loModelNeg = true := all_s loModelNeg _ 1 m6 (by simpa [List.drop_drop] using m7)
  have s5 : (loCanonMasks[7]!.toList.drop 104).all loModelNeg = true := all_s loModelNeg _ 1 m5 (by simpa [List.drop_drop] using s6)
  have s4 : (loCanonMasks[7]!.toList.drop 103).all loModelNeg = true := all_s loModelNeg _ 1 m4 (by simpa [List.drop_drop] using s5)
  have s3 : (loCanonMasks[7]!.toList.drop 102).all loModelNeg = true := all_s loModelNeg _ 1 m3 (by simpa [List.drop_drop] using s4)
  have s2 : (loCanonMasks[7]!.toList.drop 101).all loModelNeg = true := all_s loModelNeg _ 1 m2 (by simpa [List.drop_drop] using s3)
  have s1 : (loCanonMasks[7]!.toList.drop 100).all loModelNeg = true := all_s loModelNeg _ 1 m1 (by simpa [List.drop_drop] using s2)
  exact all_s loModelNeg _ 1 m0 (by simpa [List.drop_drop] using s1)
end NutzV9.LoModelsC11
