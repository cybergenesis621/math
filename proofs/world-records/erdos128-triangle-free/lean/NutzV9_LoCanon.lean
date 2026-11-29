/-
  Erdős #128 Pure Lean 4 Certificate: Pure-Kernel LO Canonical Completeness (`F_7`).
  Stitches `LoCanonPart1` + `LoCanonPart2` (all 7 extension levels `loExt0..6`, pure kernel `rfl`)
  and proves `lo_canon_iso`: EVERY triangle-free graph on `Fin 7` is isomorphic to one of the
  107 canonical LO masks in `loCanonMasks[7]!`.
-/

import NutzV9_Types
import NutzV9_LoCertData
import NutzV9_CanonFast
import NutzV9_LoCanonPart1
import NutzV9_LoCanonPart2

namespace NutzV9.LoCanon

open NutzV9 NutzV9.LoCertData NutzV9.Fast NutzV9.LoCanonPart2

private theorem h_loExt6 : checkRowRange 6 false loM7.size loT7 loM6.toList loExt6.toList = true := by
  have hM6 : loM6_p2 = loM6 := rfl
  have hM7 : loM7_p2 = loM7 := rfl
  have hT7 : loT7_p2 = loT7 := rfl
  have hc3 : checkRowRange 6 false loM7.size loT7 ((loM6.toList.drop 19).take 6) ((loExt6.toList.drop 19).take 6) = true := by
    rw [← hM6, ← hM7, ← hT7]; exact h_loExt6_c3
  have hc4 : checkRowRange 6 false loM7.size loT7 ((loM6.toList.drop 25).take 6) ((loExt6.toList.drop 25).take 6) = true := by
    rw [← hM6, ← hM7, ← hT7]; exact h_loExt6_c4
  have hc5 : checkRowRange 6 false loM7.size loT7 (loM6.toList.drop 31) (loExt6.toList.drop 31) = true := by
    rw [← hM6, ← hM7, ← hT7]; exact h_loExt6_c5
  have h45 : checkRowRange 6 false loM7.size loT7 (loM6.toList.drop 25) (loExt6.toList.drop 25) = true :=
    checkRowRange_split (loM6.toList.drop 25) (loExt6.toList.drop 25) 6 hc4
      (by simpa [List.drop_drop] using hc5) (by rfl)
  have h345 : checkRowRange 6 false loM7.size loT7 (loM6.toList.drop 19) (loExt6.toList.drop 19) = true :=
    checkRowRange_split (loM6.toList.drop 19) (loExt6.toList.drop 19) 6 hc3
      (by simpa [List.drop_drop] using h45) (by rfl)
  have h25 : checkRowRange 6 false loM7.size loT7 (loM6.toList.drop 12) (loExt6.toList.drop 12) = true :=
    checkRowRange_split (loM6.toList.drop 12) (loExt6.toList.drop 12) 7 h_loExt6_c2
      (by simpa [List.drop_drop] using h345) (by rfl)
  have h15 : checkRowRange 6 false loM7.size loT7 (loM6.toList.drop 6) (loExt6.toList.drop 6) = true :=
    checkRowRange_split (loM6.toList.drop 6) (loExt6.toList.drop 6) 6 h_loExt6_c1
      (by simpa [List.drop_drop] using h25) (by rfl)
  exact checkRowRange_split loM6.toList loExt6.toList 6 h_loExt6_c0 h15 (by rfl)

/-- **LO CANONICAL COMPLETENESS (`F_7`):**
    Every triangle-free graph `H` on `Fin 7` is isomorphic to one of the
    107 canonical LO masks `loCanonMasks[7]![m]!`. -/
theorem lo_canon_iso (H : Fin 7 → Fin 7 → Bool)
    (hsym : ∀ u v, H u v = H v u)
    (htf : ∀ u v w, H u v = true → H v w = true → H u w = false) :
    ∃ (m : Nat) (_hm : m < 107) (π : Fin 7 → Fin 7),
      (∀ a b, π a = π b → a = b) ∧
      (∀ i j : Fin 7, H (π i) (π j) = hedge 7 (loCanonMasks[7]!)[m]! i.val j.val) := by
  let restrict : (k : Nat) → (hk : k ≤ 7) → Fin k → Fin k → Bool :=
    fun _ hk i j => H ⟨i.val, by omega⟩ ⟨j.val, by omega⟩
  -- Level k = 0: empty graph `Fin 0`
  have h0_match : ∀ i j : Fin 0, restrict 0 (by omega) i j = hedge 0 loM0[0]! i.val j.val :=
    fun i => Fin.elim0 i
  obtain ⟨c1, hc1, π1, hπ1_inj, _, h1_match⟩ :=
    ext_step_iso_fast (k := 0) (by omega) false loM0[0]! loM1 (by decide) (loExt0.toList.getD 0 #[]).toList
      (checkRowRange_array_at h_loExt0 0 (by decide))
      (restrict 1 (by omega)) (fun u v => hsym _ _) (fun u v w => htf _ _ _)
      id (fun _ _ h => h) (fun hf => Bool.noConfusion hf) h0_match
  obtain ⟨c2, hc2, π2, hπ2_inj, _, h2_match⟩ :=
    ext_step_iso_fast (k := 1) (by omega) false loM1[c1]! loM2 (by decide) (loExt1.toList.getD c1 #[]).toList
      (checkRowRange_array_at h_loExt1 c1 hc1)
      (restrict 2 (by omega)) (fun u v => hsym _ _) (fun u v w => htf _ _ _)
      π1 hπ1_inj (fun hf => Bool.noConfusion hf) h1_match
  obtain ⟨c3, hc3, π3, hπ3_inj, _, h3_match⟩ :=
    ext_step_iso_fast (k := 2) (by omega) false loM2[c2]! loM3 (by decide) (loExt2.toList.getD c2 #[]).toList
      (checkRowRange_array_at h_loExt2 c2 hc2)
      (restrict 3 (by omega)) (fun u v => hsym _ _) (fun u v w => htf _ _ _)
      π2 hπ2_inj (fun hf => Bool.noConfusion hf) h2_match
  obtain ⟨c4, hc4, π4, hπ4_inj, _, h4_match⟩ :=
    ext_step_iso_fast (k := 3) (by omega) false loM3[c3]! loM4 (by decide) (loExt3.toList.getD c3 #[]).toList
      (checkRowRange_array_at h_loExt3 c3 hc3)
      (restrict 4 (by omega)) (fun u v => hsym _ _) (fun u v w => htf _ _ _)
      π3 hπ3_inj (fun hf => Bool.noConfusion hf) h3_match
  obtain ⟨c5, hc5, π5, hπ5_inj, _, h5_match⟩ :=
    ext_step_iso_fast (k := 4) (by omega) false loM4[c4]! loM5 (by decide) (loExt4.toList.getD c4 #[]).toList
      (checkRowRange_array_at h_loExt4 c4 hc4)
      (restrict 5 (by omega)) (fun u v => hsym _ _) (fun u v w => htf _ _ _)
      π4 hπ4_inj (fun hf => Bool.noConfusion hf) h4_match
  obtain ⟨c6, hc6, π6, hπ6_inj, _, h6_match⟩ :=
    ext_step_iso_fast (k := 5) (by omega) false loM5[c5]! loM6 (by decide) (loExt5.toList.getD c5 #[]).toList
      (checkRowRange_array_at h_loExt5 c5 hc5)
      (restrict 6 (by omega)) (fun u v => hsym _ _) (fun u v w => htf _ _ _)
      π5 hπ5_inj (fun hf => Bool.noConfusion hf) h5_match
  obtain ⟨c7, hc7, π7, hπ7_inj, _, h7_match⟩ :=
    ext_step_iso_fast (k := 6) (by omega) false loM6[c6]! loM7 (by decide) (loExt6.toList.getD c6 #[]).toList
      (checkRowRange_array_at h_loExt6 c6 hc6)
      H hsym htf
      π6 hπ6_inj (fun hf => Bool.noConfusion hf) h6_match
  exact ⟨c7, hc7, π7, hπ7_inj, h7_match⟩

end NutzV9.LoCanon
