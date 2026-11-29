/-
  Erdős #128 Pure Lean 4 Certificate: Combined Pure-Kernel LO Model Negativity (All 107 Models!).
-/
import NutzV9_CanonFast
import NutzV9_PSD
import NutzV9_LoCertData
import NutzV9_LoEval
import NutzV9_LoModelsC00
import NutzV9_LoModelsC01
import NutzV9_LoModelsC02
import NutzV9_LoModelsC03
import NutzV9_LoModelsC04
import NutzV9_LoModelsC05
import NutzV9_LoModelsC06
import NutzV9_LoModelsC07
import NutzV9_LoModelsC08
import NutzV9_LoModelsC09
import NutzV9_LoModelsC10
import NutzV9_LoModelsC11

namespace NutzV9.LoModels
open NutzV9 NutzV9.Fast NutzV9.PSD NutzV9.LoCertData NutzV9.LoEval
open NutzV9.LoModelsC00 NutzV9.LoModelsC01 NutzV9.LoModelsC02 NutzV9.LoModelsC03
open NutzV9.LoModelsC04 NutzV9.LoModelsC05 NutzV9.LoModelsC06 NutzV9.LoModelsC07
open NutzV9.LoModelsC08 NutzV9.LoModelsC09 NutzV9.LoModelsC10 NutzV9.LoModelsC11

private theorem all_split {α : Type} (p : α → Bool) (xs : List α) (k : Nat)
    (h1 : (xs.take k).all p = true) (h2 : (xs.drop k).all p = true) : xs.all p = true := by
  rw [← List.take_append_drop k xs, List.all_append, Bool.and_eq_true]
  exact ⟨h1, h2⟩

private theorem lo_all_107_bool : loCanonMasks[7]!.toList.all loModelNeg = true := by
  have h10 : (loCanonMasks[7]!.toList.drop 90).all loModelNeg = true :=
    all_split loModelNeg _ 9 lo_neg_c10 (by simpa [List.drop_drop] using lo_neg_c11)
  have h9 : (loCanonMasks[7]!.toList.drop 81).all loModelNeg = true :=
    all_split loModelNeg _ 9 lo_neg_c9 (by simpa [List.drop_drop] using h10)
  have h8 : (loCanonMasks[7]!.toList.drop 72).all loModelNeg = true :=
    all_split loModelNeg _ 9 lo_neg_c8 (by simpa [List.drop_drop] using h9)
  have h7 : (loCanonMasks[7]!.toList.drop 63).all loModelNeg = true :=
    all_split loModelNeg _ 9 lo_neg_c7 (by simpa [List.drop_drop] using h8)
  have h6 : (loCanonMasks[7]!.toList.drop 54).all loModelNeg = true :=
    all_split loModelNeg _ 9 lo_neg_c6 (by simpa [List.drop_drop] using h7)
  have h5 : (loCanonMasks[7]!.toList.drop 45).all loModelNeg = true :=
    all_split loModelNeg _ 9 lo_neg_c5 (by simpa [List.drop_drop] using h6)
  have h4 : (loCanonMasks[7]!.toList.drop 36).all loModelNeg = true :=
    all_split loModelNeg _ 9 lo_neg_c4 (by simpa [List.drop_drop] using h5)
  have h3 : (loCanonMasks[7]!.toList.drop 27).all loModelNeg = true :=
    all_split loModelNeg _ 9 lo_neg_c3 (by simpa [List.drop_drop] using h4)
  have h2 : (loCanonMasks[7]!.toList.drop 18).all loModelNeg = true :=
    all_split loModelNeg _ 9 lo_neg_c2 (by simpa [List.drop_drop] using h3)
  have h1 : (loCanonMasks[7]!.toList.drop 9).all loModelNeg = true :=
    all_split loModelNeg _ 9 lo_neg_c1 (by simpa [List.drop_drop] using h2)
  exact all_split loModelNeg _ 9 lo_neg_c0 h1

theorem lo_all_107_neg (m : Nat) (hm : m < 107) :
    sumAllPerm 7 (fun p =>
      loTotalGen (fun i j : Fin 7 => hedge 7 (loCanonMasks[7]!)[m]! i.val j.val)
        (p 0) (p 1) (p 2) (p 3) (p 4) (p 5) (p 6)) < 0 := by
  have hsz : (loCanonMasks[7]!).size = 107 := rfl
  have hm' : m < (loCanonMasks[7]!).size := by omega
  have hmem : (loCanonMasks[7]!)[m]! ∈ (loCanonMasks[7]!).toList := by
    have h1 := list_getD_eq_array_get! (loCanonMasks[7]!) m hm'
    rw [← h1, List.getD_eq_getElem?_getD]
    have hlt : m < (loCanonMasks[7]!).toList.length := by simpa using hm'
    have h2 : (loCanonMasks[7]!).toList[m]? = some (loCanonMasks[7]!).toList[m] := by simp [hlt]
    rw [h2]; exact List.getElem_mem hlt
  have hok : loModelNeg (loCanonMasks[7]!)[m]! = true :=
    List.all_eq_true.mp lo_all_107_bool _ hmem
  exact loModelNeg_sound (loCanonMasks[7]!)[m]! hok

end NutzV9.LoModels
