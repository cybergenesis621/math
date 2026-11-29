/-
  Erdős #128 Pure Lean 4 Certificate: Combined Pure-Kernel HI Model Negativity (All 111 Models!).
-/
import NutzV9_CanonFast
import NutzV9_PSD
import NutzV9_HiCertData
import NutzV9_HiEval
import NutzV9_HiModelsPart1
import NutzV9_HiModelsPart2

namespace NutzV9.HiModels
open NutzV9 NutzV9.Fast NutzV9.PSD NutzV9.HiCertData NutzV9.HiEval NutzV9.HiModelsPart2

private theorem all_split {α : Type} (p : α → Bool) (xs : List α) (k : Nat)
    (h1 : (xs.take k).all p = true) (h2 : (xs.drop k).all p = true) : xs.all p = true := by
  rw [← List.take_append_drop k xs, List.all_append, Bool.and_eq_true]
  exact ⟨h1, h2⟩

private theorem hi_all_111_bool : hiCanonMasks[6]!.toList.all hiModelNeg = true := by
  have h45 : (hiCanonMasks[6]!.toList.drop 75).all hiModelNeg = true :=
    all_split hiModelNeg _ 18 hi_neg_c4 (by simpa [List.drop_drop] using hi_neg_c5)
  have h35 : (hiCanonMasks[6]!.toList.drop 56).all hiModelNeg = true :=
    all_split hiModelNeg _ 19 hi_neg_c3 (by simpa [List.drop_drop] using h45)
  have h25 : (hiCanonMasks[6]!.toList.drop 38).all hiModelNeg = true :=
    all_split hiModelNeg _ 18 hi_neg_c2 (by simpa [List.drop_drop] using h35)
  have h15 : (hiCanonMasks[6]!.toList.drop 19).all hiModelNeg = true :=
    all_split hiModelNeg _ 19 hi_neg_c1 (by simpa [List.drop_drop] using h25)
  exact all_split hiModelNeg _ 19 hi_neg_c0 h15

theorem hi_all_111_neg (m : Nat) (hm : m < 111) :
    sumAllPerm 5 (fun p =>
      hiTotalGen (fun i j : Fin 6 => hedge 6 (hiCanonMasks[6]!)[m]! i.val j.val)
        ⟨0, by omega⟩ (p 0).succ (p 1).succ (p 2).succ (p 3).succ (p 4).succ) < 0 := by
  have hsz : (hiCanonMasks[6]!).size = 111 := rfl
  have hm' : m < (hiCanonMasks[6]!).size := by omega
  have hmem : (hiCanonMasks[6]!)[m]! ∈ (hiCanonMasks[6]!).toList := by
    have h1 := list_getD_eq_array_get! (hiCanonMasks[6]!) m hm'
    rw [← h1, List.getD_eq_getElem?_getD]
    have hlt : m < (hiCanonMasks[6]!).toList.length := by simpa using hm'
    have h2 : (hiCanonMasks[6]!).toList[m]? = some (hiCanonMasks[6]!).toList[m] := by simp [hlt]
    rw [h2]; exact List.getElem_mem hlt
  have hok : hiModelNeg (hiCanonMasks[6]!)[m]! = true :=
    List.all_eq_true.mp hi_all_111_bool _ hmem
  exact hiModelNeg_sound (hiCanonMasks[6]!)[m]! hok

end NutzV9.HiModels
