import GodelAscension.CoreKernel
import GodelAscension.FiniteGroupCodeBridge
import GodelAscension.Cayley_AC_6_4_Group
import GodelAscension.Cayley_AC_6_3_SchemeA_Base
import GodelAscension.Cayley_AC_6_3_SchemeA_C0
import GodelAscension.Cayley_AC_6_3_SchemeA_C1
import GodelAscension.Cayley_AC_6_3_SchemeA
import GodelAscension.Cayley_AC_6_3_SchemeB_H
import GodelAscension.Cayley_AC_6_3_SchemeB_Core
import GodelAscension.Cayley_AC_6_3_SchemeB_F20
import GodelAscension.Cayley_AC_6_3_SchemeB
import GodelAscension.Cayley_AC_6_3_Cert_Base
import GodelAscension.Cayley_AC_6_3_BlocksF20_Def
import GodelAscension.Cayley_AC_6_3_BlocksF20_S0
import GodelAscension.Cayley_AC_6_3_BlocksF20_S1
import GodelAscension.Cayley_AC_6_3_BlocksF20_S2
import GodelAscension.Cayley_AC_6_3_BlocksF20_S3
import GodelAscension.Cayley_AC_6_3_BlocksF20_S4
import GodelAscension.Cayley_AC_6_3_BlocksF20_S5
import GodelAscension.Cayley_AC_6_3_BlocksF20_S6
import GodelAscension.Cayley_AC_6_3_BlocksF20_S7
import GodelAscension.Cayley_AC_6_3_BlocksF20_S8
import GodelAscension.Cayley_AC_6_3_BlocksF20_S9
import GodelAscension.Cayley_AC_6_3_BlocksF20_S10
import GodelAscension.Cayley_AC_6_3_BlocksF20_S11
import GodelAscension.Cayley_AC_6_3_BlocksF20_S12
import GodelAscension.Cayley_AC_6_3_BlocksF20_S13
import GodelAscension.Cayley_AC_6_3_BlocksF20_S14
import GodelAscension.Cayley_AC_6_3_BlocksF20_S15
import GodelAscension.Cayley_AC_6_3_BlocksF20_S16
import GodelAscension.Cayley_AC_6_3_BlocksF20_S17
import GodelAscension.Cayley_AC_6_3_BlocksF20_S18

namespace GodelAscension.Cayley_AC_6_3_BlocksF20

open GodelAscension.CoreKernel
open GodelAscension.FiniteGroupCodeBridge
open GodelAscension.Cayley_AC_6_4_Group
open GodelAscension.Cayley_AC_6_3_SchemeA_Base
open GodelAscension.Cayley_AC_6_3_SchemeA_C0
open GodelAscension.Cayley_AC_6_3_SchemeA_C1
open GodelAscension.Cayley_AC_6_3_SchemeA
open GodelAscension.Cayley_AC_6_3_SchemeB_H
open GodelAscension.Cayley_AC_6_3_SchemeB_Core
open GodelAscension.Cayley_AC_6_3_SchemeB_F20
open GodelAscension.Cayley_AC_6_3_SchemeB
open GodelAscension.Cayley_AC_6_3_Cert_Base
open GodelAscension.Cayley_AC_6_3_BlocksF20_Def
open GodelAscension.Cayley_AC_6_3_BlocksF20_S0
open GodelAscension.Cayley_AC_6_3_BlocksF20_S1
open GodelAscension.Cayley_AC_6_3_BlocksF20_S2
open GodelAscension.Cayley_AC_6_3_BlocksF20_S3
open GodelAscension.Cayley_AC_6_3_BlocksF20_S4
open GodelAscension.Cayley_AC_6_3_BlocksF20_S5
open GodelAscension.Cayley_AC_6_3_BlocksF20_S6
open GodelAscension.Cayley_AC_6_3_BlocksF20_S7
open GodelAscension.Cayley_AC_6_3_BlocksF20_S8
open GodelAscension.Cayley_AC_6_3_BlocksF20_S9
open GodelAscension.Cayley_AC_6_3_BlocksF20_S10
open GodelAscension.Cayley_AC_6_3_BlocksF20_S11
open GodelAscension.Cayley_AC_6_3_BlocksF20_S12
open GodelAscension.Cayley_AC_6_3_BlocksF20_S13
open GodelAscension.Cayley_AC_6_3_BlocksF20_S14
open GodelAscension.Cayley_AC_6_3_BlocksF20_S15
open GodelAscension.Cayley_AC_6_3_BlocksF20_S16
open GodelAscension.Cayley_AC_6_3_BlocksF20_S17
open GodelAscension.Cayley_AC_6_3_BlocksF20_S18

theorem b0_row_all (a : Fin 37) : checkM1F20Row a = true := by
  rcases a with ⟨av, hav⟩; match av, hav with
  | 0, _ => exact b0_row_0
  | 1, _ => exact b0_row_1
  | 2, _ => exact b0_row_2
  | 3, _ => exact b0_row_3
  | 4, _ => exact b0_row_4
  | 5, _ => exact b0_row_5
  | 6, _ => exact b0_row_6
  | 7, _ => exact b0_row_7
  | 8, _ => exact b0_row_8
  | 9, _ => exact b0_row_9
  | 10, _ => exact b0_row_10
  | 11, _ => exact b0_row_11
  | 12, _ => exact b0_row_12
  | 13, _ => exact b0_row_13
  | 14, _ => exact b0_row_14
  | 15, _ => exact b0_row_15
  | 16, _ => exact b0_row_16
  | 17, _ => exact b0_row_17
  | 18, _ => exact b0_row_18
  | 19, _ => exact b0_row_19
  | 20, _ => exact b0_row_20
  | 21, _ => exact b0_row_21
  | 22, _ => exact b0_row_22
  | 23, _ => exact b0_row_23
  | 24, _ => exact b0_row_24
  | 25, _ => exact b0_row_25
  | 26, _ => exact b0_row_26
  | 27, _ => exact b0_row_27
  | 28, _ => exact b0_row_28
  | 29, _ => exact b0_row_29
  | 30, _ => exact b0_row_30
  | 31, _ => exact b0_row_31
  | 32, _ => exact b0_row_32
  | 33, _ => exact b0_row_33
  | 34, _ => exact b0_row_34
  | 35, _ => exact b0_row_35
  | 36, _ => exact b0_row_36
  | _ + 37, h => omega

theorem s6PairOrb3_eq_fast_F20 (a : Fin 37) (yb : Fin 720) (r : Fin 112) :
    (s6PairOrb3 (m1F20Rep a) yb == some r) =
    ((if Nat.blt (classOrb3Raw (m1F20Rep a)) 8 then
        redPairOrb3RawNat (classOrb3Raw (m1F20Rep a)) (toFin6FastRaw ((ofFin6 (conjToClassRep3 (m1F20Rep a))).conj (ofFin6 yb)))
      else 112) == r.val) := by
  rw [s6PairOrb3_eq_optFast, optFin112_beq_iff]; rfl

theorem block0_matches_m1F20 (r : Fin 112) (i j : Fin 37) :
    block_0.A r i j = s6Scheme3.m1Entry m1BasisF20 r i j := by
  have hck := Bool.and_eq_true_iff.mp (allFinFast_true (b0_row_all i) r)
  have hU := allFinFast_true b0_upper_ok r
  let F : Fin 37 → Int := fun b =>
    m1F20Size i * listCountInt ((m1F20List b).map fun yb =>
      if Nat.blt (classOrb3Raw (m1F20Rep i)) 8 then
        redPairOrb3RawNat (classOrb3Raw (m1F20Rep i)) (toFin6FastRaw ((ofFin6 (conjToClassRep3 (m1F20Rep i))).conj (ofFin6 yb)))
      else 112) (fun o => o == r.val)
  have hLHS : block_0.A r i j = F j := by
    change sparseSymAt (sparseA_0 r) i.val j.val = F j
    by_cases hij : i.val ≤ j.val
    · rw [← sparseSymAt_filter_row_le (sparseA_0 r) hU i.val j.val hij]
      rw [← listSEEq_sound _ _ hck.1, filterMap_upper_comp_eq_int]
      unfold m1F20RowOrbs; rw [List.filterMap_map]; simp only [Function.comp_def]
      exact sparseSymAt_upper_filterMap i.val F j hij
    · have hji : j.val < i.val := by omega
      rw [← sparseSymAt_filter_col_lt (sparseA_0 r) hU i.val j.val hji]
      rw [← listSEEq_sound _ _ hck.2, filterMap_lower_comp_eq_int]
      unfold m1F20RowOrbs; rw [List.filterMap_map]; simp only [Function.comp_def]
      exact sparseSymAt_lower_filterMap i.val F j hji
  rw [hLHS]; dsimp only [F]; rw [listCountInt_map]
  change _ = m1F20Size i * sumInt (fun yb : Fin 720 => if (F20OrbOf yb == m1F20OI j) = true then (if s6PairOrb3 (m1F20Rep i) yb == some r then 1 else 0) else 0)
  apply congrArg (m1F20Size i * ·)
  have hmem : ∀ y : Fin 720, y ∈ m1F20List j ↔ (F20OrbOf y == m1F20OI j) = true := by
    rw [(m1F20_eq_orb j).2.2]; exact F20_mem_iff ⟨m1F20OI j, m1F20_oi_lt j⟩
  have hnd : (m1F20List j).Nodup := by
    rw [(m1F20_eq_orb j).2.2]
    have h := allFinFast_true F20_p2 ⟨m1F20OI j, m1F20_oi_lt j⟩; simp only [Bool.and_eq_true] at h
    exact listNodup720B_true _ h.1.1
  rw [sumInt_filter_eq_listCount (m1F20List j) hnd (fun y => F20OrbOf y == m1F20OI j) hmem]
  have hf : (fun yb : Fin 720 => (if Nat.blt (classOrb3Raw (m1F20Rep i)) 8 then
      redPairOrb3RawNat (classOrb3Raw (m1F20Rep i)) (toFin6FastRaw ((ofFin6 (conjToClassRep3 (m1F20Rep i))).conj (ofFin6 yb)))
    else 112) == r.val) = (fun yb : Fin 720 => s6PairOrb3 (m1F20Rep i) yb == some r) := by
    funext yb; exact (s6PairOrb3_eq_fast_F20 i yb r).symm
  rw [hf]


end GodelAscension.Cayley_AC_6_3_BlocksF20
