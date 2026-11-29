/-
  Erdős #128 Pure Lean 4 Certificate: Pure-Kernel HI Canonical Completeness (`F_6^{(1)}`).
  Verifies ALL 5 extension levels (`hiExt1..5`) by pure kernel `rfl` (ZERO `native_decide`, ZERO axioms!)
  and proves `hi_canon_iso`: EVERY triangle-free graph on `Fin 6` is 1-rooted isomorphic (fixing `0`)
  to one of the 111 canonical HI masks in `hiCanonMasks[6]!`.
-/

import NutzV9_Types
import NutzV9_HiCertData
import NutzV9_CanonFast

namespace NutzV9.HiCanon

open NutzV9 NutzV9.HiCertData NutzV9.Fast

set_option maxHeartbeats 4000000

private def hiM1 := hiCanonMasks[1]!
private def hiM2 := hiCanonMasks[2]!
private def hiM3 := hiCanonMasks[3]!
private def hiM4 := hiCanonMasks[4]!
private def hiM5 := hiCanonMasks[5]!
private def hiM6 := hiCanonMasks[6]!

private def hiT2 := buildNatTreeL 7 hiM2.toList
private def hiT3 := buildNatTreeL 7 hiM3.toList
private def hiT4 := buildNatTreeL 7 hiM4.toList
private def hiT5 := buildNatTreeL 7 hiM5.toList
private def hiT6 := buildNatTreeL 7 hiM6.toList

private theorem h_ext1 : checkRowRange 1 true hiM2.size hiT2 hiM1.toList hiExt1.toList = true := rfl
private theorem h_ext2 : checkRowRange 2 true hiM3.size hiT3 hiM2.toList hiExt2.toList = true := rfl
private theorem h_ext3 : checkRowRange 3 true hiM4.size hiT4 hiM3.toList hiExt3.toList = true := rfl
private theorem h_ext4 : checkRowRange 4 true hiM5.size hiT5 hiM4.toList hiExt4.toList = true := rfl

-- Split 35 rows of `hiExt5` into 4 chunks (pure kernel `rfl`, zero `maxHeartbeats` risk!)
private theorem h_ext5_c0 : checkRowRange 5 true hiM6.size hiT6 (hiM5.toList.take 9) (hiExt5.toList.take 9) = true := rfl
private theorem h_ext5_c1 : checkRowRange 5 true hiM6.size hiT6 ((hiM5.toList.drop 9).take 9) ((hiExt5.toList.drop 9).take 9) = true := rfl
private theorem h_ext5_c2 : checkRowRange 5 true hiM6.size hiT6 ((hiM5.toList.drop 18).take 9) ((hiExt5.toList.drop 18).take 9) = true := rfl
private theorem h_ext5_c3 : checkRowRange 5 true hiM6.size hiT6 (hiM5.toList.drop 27) (hiExt5.toList.drop 27) = true := rfl

private theorem h_ext5 : checkRowRange 5 true hiM6.size hiT6 hiM5.toList hiExt5.toList = true := by
  have h23 : checkRowRange 5 true hiM6.size hiT6 (hiM5.toList.drop 18) (hiExt5.toList.drop 18) = true :=
    checkRowRange_split (hiM5.toList.drop 18) (hiExt5.toList.drop 18) 9 h_ext5_c2
      (by simpa [List.drop_drop] using h_ext5_c3) (by rfl)
  have h123 : checkRowRange 5 true hiM6.size hiT6 (hiM5.toList.drop 9) (hiExt5.toList.drop 9) = true :=
    checkRowRange_split (hiM5.toList.drop 9) (hiExt5.toList.drop 9) 9 h_ext5_c1
      (by simpa [List.drop_drop] using h23) (by rfl)
  exact checkRowRange_split hiM5.toList hiExt5.toList 9 h_ext5_c0 h123 (by rfl)

/-- **HI CANONICAL COMPLETENESS (`F_6^{(1)}`):**
    Every triangle-free graph `H` on `Fin 6` is 1-rooted isomorphic (fixing `0`) to one of the
    111 canonical HI masks `hiCanonMasks[6]![m]!`. -/
theorem hi_canon_iso (H : Fin 6 → Fin 6 → Bool)
    (hsym : ∀ u v, H u v = H v u)
    (htf : ∀ u v w, H u v = true → H v w = true → H u w = false) :
    ∃ (m : Nat) (_hm : m < 111) (π : Fin 6 → Fin 6),
      (∀ a b, π a = π b → a = b) ∧
      π ⟨0, by omega⟩ = ⟨0, by omega⟩ ∧
      (∀ i j : Fin 6, H (π i) (π j) = hedge 6 (hiCanonMasks[6]!)[m]! i.val j.val) := by
  have hself : ∀ x : Fin 6, H x x = false := by
    intro x; apply Decidable.byContradiction; intro h
    have ht : H x x = true := by cases hx : H x x <;> simp_all
    have hb := htf x x x ht ht; rw [ht] at hb; exact Bool.noConfusion hb
  let restrict : (k : Nat) → (hk : k ≤ 6) → Fin k → Fin k → Bool :=
    fun _ hk i j => H ⟨i.val, by omega⟩ ⟨j.val, by omega⟩
  -- Level k = 1: single vertex 0, `hiM1[0]! = 0`
  have h1_match : ∀ i j : Fin 1, restrict 1 (by omega) i j = hedge 1 hiM1[0]! i.val j.val := by
    intro i j
    have hi : i = ⟨0, by omega⟩ := Fin.ext (by omega)
    have hj : j = ⟨0, by omega⟩ := Fin.ext (by omega)
    subst hi; subst hj; exact hself ⟨0, by omega⟩
  -- Step 1 -> 2
  obtain ⟨c2, hc2, π2, hπ2_inj, hπ2_0, h2_match⟩ :=
    ext_step_iso_fast (k := 1) (by omega) true hiM1[0]! hiM2 (by decide) (hiExt1.toList.getD 0 #[]).toList
      (checkRowRange_array_at h_ext1 0 (by decide))
      (restrict 2 (by omega)) (fun u v => hsym _ _) (fun u v w => htf _ _ _)
      id (fun _ _ h => h) (fun _ _ => rfl) h1_match
  -- Step 2 -> 3
  obtain ⟨c3, hc3, π3, hπ3_inj, hπ3_0, h3_match⟩ :=
    ext_step_iso_fast (k := 2) (by omega) true hiM2[c2]! hiM3 (by decide) (hiExt2.toList.getD c2 #[]).toList
      (checkRowRange_array_at h_ext2 c2 hc2)
      (restrict 3 (by omega)) (fun u v => hsym _ _) (fun u v w => htf _ _ _)
      π2 hπ2_inj (fun hf _ => hπ2_0 hf) h2_match
  -- Step 3 -> 4
  obtain ⟨c4, hc4, π4, hπ4_inj, hπ4_0, h4_match⟩ :=
    ext_step_iso_fast (k := 3) (by omega) true hiM3[c3]! hiM4 (by decide) (hiExt3.toList.getD c3 #[]).toList
      (checkRowRange_array_at h_ext3 c3 hc3)
      (restrict 4 (by omega)) (fun u v => hsym _ _) (fun u v w => htf _ _ _)
      π3 hπ3_inj (fun hf _ => hπ3_0 hf) h3_match
  -- Step 4 -> 5
  obtain ⟨c5, hc5, π5, hπ5_inj, hπ5_0, h5_match⟩ :=
    ext_step_iso_fast (k := 4) (by omega) true hiM4[c4]! hiM5 (by decide) (hiExt4.toList.getD c4 #[]).toList
      (checkRowRange_array_at h_ext4 c4 hc4)
      (restrict 5 (by omega)) (fun u v => hsym _ _) (fun u v w => htf _ _ _)
      π4 hπ4_inj (fun hf _ => hπ4_0 hf) h4_match
  -- Step 5 -> 6
  obtain ⟨c6, hc6, π6, hπ6_inj, hπ6_0, h6_match⟩ :=
    ext_step_iso_fast (k := 5) (by omega) true hiM5[c5]! hiM6 (by decide) (hiExt5.toList.getD c5 #[]).toList
      (checkRowRange_array_at h_ext5 c5 hc5)
      H hsym htf
      π5 hπ5_inj (fun hf _ => hπ5_0 hf) h5_match
  exact ⟨c6, hc6, π6, hπ6_inj, hπ6_0 rfl, h6_match⟩

end NutzV9.HiCanon
