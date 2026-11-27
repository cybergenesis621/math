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
import GodelAscension.Cayley_AC_6_3_BlocksS4_Def
import GodelAscension.Cayley_AC_6_3_BlocksS4_S0
import GodelAscension.Cayley_AC_6_3_BlocksS4_S1
import GodelAscension.Cayley_AC_6_3_BlocksS4_S2
import GodelAscension.Cayley_AC_6_3_BlocksS4_S3
import GodelAscension.Cayley_AC_6_3_BlocksS4_S4
import GodelAscension.Cayley_AC_6_3_BlocksS4_S5
import GodelAscension.Cayley_AC_6_3_BlocksS4_S6
import GodelAscension.Cayley_AC_6_3_BlocksS4_S7
import GodelAscension.Cayley_AC_6_3_BlocksS4_S8
import GodelAscension.Cayley_AC_6_3_BlocksS4_S9
import GodelAscension.Cayley_AC_6_3_BlocksS4_S10
import GodelAscension.Cayley_AC_6_3_BlocksS4_S11
import GodelAscension.Cayley_AC_6_3_BlocksS4_S12
import GodelAscension.Cayley_AC_6_3_BlocksS4_S13
import GodelAscension.Cayley_AC_6_3_BlocksS4_S14
import GodelAscension.Cayley_AC_6_3_BlocksS4_S15
import GodelAscension.Cayley_AC_6_3_BlocksS4_S16
import GodelAscension.Cayley_AC_6_3_BlocksS4_S17
import GodelAscension.Cayley_AC_6_3_BlocksS4_S18
import GodelAscension.Cayley_AC_6_3_BlocksS4_S19
import GodelAscension.Cayley_AC_6_3_BlocksS4_S20
import GodelAscension.Cayley_AC_6_3_BlocksS4_S21
import GodelAscension.Cayley_AC_6_3_BlocksS4_S22
import GodelAscension.Cayley_AC_6_3_BlocksS4_S23
import GodelAscension.Cayley_AC_6_3_BlocksS4_S24
import GodelAscension.Cayley_AC_6_3_BlocksS4_S25
import GodelAscension.Cayley_AC_6_3_BlocksS4_S26
import GodelAscension.Cayley_AC_6_3_BlocksS4_S27
import GodelAscension.Cayley_AC_6_3_BlocksS4_S28
import GodelAscension.Cayley_AC_6_3_BlocksS4_S29
import GodelAscension.Cayley_AC_6_3_BlocksS4_S30
import GodelAscension.Cayley_AC_6_3_BlocksS4_S31
import GodelAscension.Cayley_AC_6_3_BlocksS4_S32
import GodelAscension.Cayley_AC_6_3_BlocksS4_S33
import GodelAscension.Cayley_AC_6_3_BlocksS4_S34
import GodelAscension.Cayley_AC_6_3_BlocksS4_S35
import GodelAscension.Cayley_AC_6_3_BlocksS4_S36
import GodelAscension.Cayley_AC_6_3_BlocksS4_S37

namespace GodelAscension.Cayley_AC_6_3_BlocksS4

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
open GodelAscension.Cayley_AC_6_3_BlocksS4_Def
open GodelAscension.Cayley_AC_6_3_BlocksS4_S0
open GodelAscension.Cayley_AC_6_3_BlocksS4_S1
open GodelAscension.Cayley_AC_6_3_BlocksS4_S2
open GodelAscension.Cayley_AC_6_3_BlocksS4_S3
open GodelAscension.Cayley_AC_6_3_BlocksS4_S4
open GodelAscension.Cayley_AC_6_3_BlocksS4_S5
open GodelAscension.Cayley_AC_6_3_BlocksS4_S6
open GodelAscension.Cayley_AC_6_3_BlocksS4_S7
open GodelAscension.Cayley_AC_6_3_BlocksS4_S8
open GodelAscension.Cayley_AC_6_3_BlocksS4_S9
open GodelAscension.Cayley_AC_6_3_BlocksS4_S10
open GodelAscension.Cayley_AC_6_3_BlocksS4_S11
open GodelAscension.Cayley_AC_6_3_BlocksS4_S12
open GodelAscension.Cayley_AC_6_3_BlocksS4_S13
open GodelAscension.Cayley_AC_6_3_BlocksS4_S14
open GodelAscension.Cayley_AC_6_3_BlocksS4_S15
open GodelAscension.Cayley_AC_6_3_BlocksS4_S16
open GodelAscension.Cayley_AC_6_3_BlocksS4_S17
open GodelAscension.Cayley_AC_6_3_BlocksS4_S18
open GodelAscension.Cayley_AC_6_3_BlocksS4_S19
open GodelAscension.Cayley_AC_6_3_BlocksS4_S20
open GodelAscension.Cayley_AC_6_3_BlocksS4_S21
open GodelAscension.Cayley_AC_6_3_BlocksS4_S22
open GodelAscension.Cayley_AC_6_3_BlocksS4_S23
open GodelAscension.Cayley_AC_6_3_BlocksS4_S24
open GodelAscension.Cayley_AC_6_3_BlocksS4_S25
open GodelAscension.Cayley_AC_6_3_BlocksS4_S26
open GodelAscension.Cayley_AC_6_3_BlocksS4_S27
open GodelAscension.Cayley_AC_6_3_BlocksS4_S28
open GodelAscension.Cayley_AC_6_3_BlocksS4_S29
open GodelAscension.Cayley_AC_6_3_BlocksS4_S30
open GodelAscension.Cayley_AC_6_3_BlocksS4_S31
open GodelAscension.Cayley_AC_6_3_BlocksS4_S32
open GodelAscension.Cayley_AC_6_3_BlocksS4_S33
open GodelAscension.Cayley_AC_6_3_BlocksS4_S34
open GodelAscension.Cayley_AC_6_3_BlocksS4_S35
open GodelAscension.Cayley_AC_6_3_BlocksS4_S36
open GodelAscension.Cayley_AC_6_3_BlocksS4_S37

theorem b1_row_all (a : Fin 38) : checkM1S4Row a = true := by
  rcases a with ⟨av, hav⟩; match av, hav with
  | 0, _ => exact b1_row_0
  | 1, _ => exact b1_row_1
  | 2, _ => exact b1_row_2
  | 3, _ => exact b1_row_3
  | 4, _ => exact b1_row_4
  | 5, _ => exact b1_row_5
  | 6, _ => exact b1_row_6
  | 7, _ => exact b1_row_7
  | 8, _ => exact b1_row_8
  | 9, _ => exact b1_row_9
  | 10, _ => exact b1_row_10
  | 11, _ => exact b1_row_11
  | 12, _ => exact b1_row_12
  | 13, _ => exact b1_row_13
  | 14, _ => exact b1_row_14
  | 15, _ => exact b1_row_15
  | 16, _ => exact b1_row_16
  | 17, _ => exact b1_row_17
  | 18, _ => exact b1_row_18
  | 19, _ => exact b1_row_19
  | 20, _ => exact b1_row_20
  | 21, _ => exact b1_row_21
  | 22, _ => exact b1_row_22
  | 23, _ => exact b1_row_23
  | 24, _ => exact b1_row_24
  | 25, _ => exact b1_row_25
  | 26, _ => exact b1_row_26
  | 27, _ => exact b1_row_27
  | 28, _ => exact b1_row_28
  | 29, _ => exact b1_row_29
  | 30, _ => exact b1_row_30
  | 31, _ => exact b1_row_31
  | 32, _ => exact b1_row_32
  | 33, _ => exact b1_row_33
  | 34, _ => exact b1_row_34
  | 35, _ => exact b1_row_35
  | 36, _ => exact b1_row_36
  | 37, _ => exact b1_row_37
  | _ + 38, h => omega

theorem s6PairOrb3_eq_fast_S4 (a : Fin 38) (yb : Fin 720) (r : Fin 112) :
    (s6PairOrb3 (m1S4Rep a) yb == some r) =
    ((if Nat.blt (classOrb3Raw (m1S4Rep a)) 8 then
        redPairOrb3RawNat (classOrb3Raw (m1S4Rep a)) (toFin6FastRaw ((ofFin6 (conjToClassRep3 (m1S4Rep a))).conj (ofFin6 yb)))
      else 112) == r.val) := by
  rw [s6PairOrb3_eq_optFast, optFin112_beq_iff]; rfl

theorem block1_matches_m1S4 (r : Fin 112) (i j : Fin 38) :
    block_1.A r i j = s6Scheme3.m1Entry m1BasisS4 r i j := by
  have hck := Bool.and_eq_true_iff.mp (allFinFast_true (b1_row_all i) r)
  have hU := allFinFast_true b1_upper_ok r
  let F : Fin 38 → Int := fun b =>
    m1S4Size i * listCountInt ((m1S4List b).map fun yb =>
      if Nat.blt (classOrb3Raw (m1S4Rep i)) 8 then
        redPairOrb3RawNat (classOrb3Raw (m1S4Rep i)) (toFin6FastRaw ((ofFin6 (conjToClassRep3 (m1S4Rep i))).conj (ofFin6 yb)))
      else 112) (fun o => o == r.val)
  have hLHS : block_1.A r i j = F j := by
    change sparseSymAt (sparseA_1 r) i.val j.val = F j
    by_cases hij : i.val ≤ j.val
    · rw [← sparseSymAt_filter_row_le (sparseA_1 r) hU i.val j.val hij]
      rw [← listSEEq_sound _ _ hck.1, filterMap_upper_comp_eq_int]
      unfold m1S4RowOrbs; rw [List.filterMap_map]; simp only [Function.comp_def]
      exact sparseSymAt_upper_filterMap i.val F j hij
    · have hji : j.val < i.val := by omega
      rw [← sparseSymAt_filter_col_lt (sparseA_1 r) hU i.val j.val hji]
      rw [← listSEEq_sound _ _ hck.2, filterMap_lower_comp_eq_int]
      unfold m1S4RowOrbs; rw [List.filterMap_map]; simp only [Function.comp_def]
      exact sparseSymAt_lower_filterMap i.val F j hji
  rw [hLHS]; dsimp only [F]; rw [listCountInt_map]
  change _ = m1S4Size i * sumInt (fun yb : Fin 720 => if (S4OrbOf yb == m1S4OI j) = true then (if s6PairOrb3 (m1S4Rep i) yb == some r then 1 else 0) else 0)
  apply congrArg (m1S4Size i * ·)
  have hmem : ∀ y : Fin 720, y ∈ m1S4List j ↔ (S4OrbOf y == m1S4OI j) = true := by
    rw [(m1S4_eq_orb j).2.2]; exact S4_mem_iff ⟨m1S4OI j, m1S4_oi_lt j⟩
  have hnd : (m1S4List j).Nodup := by
    rw [(m1S4_eq_orb j).2.2]
    have h := allFinFast_true S4_p2 ⟨m1S4OI j, m1S4_oi_lt j⟩; simp only [Bool.and_eq_true] at h
    exact listNodup720B_true _ h.1.1
  rw [sumInt_filter_eq_listCount (m1S4List j) hnd (fun y => S4OrbOf y == m1S4OI j) hmem]
  have hf : (fun yb : Fin 720 => (if Nat.blt (classOrb3Raw (m1S4Rep i)) 8 then
      redPairOrb3RawNat (classOrb3Raw (m1S4Rep i)) (toFin6FastRaw ((ofFin6 (conjToClassRep3 (m1S4Rep i))).conj (ofFin6 yb)))
    else 112) == r.val) = (fun yb : Fin 720 => s6PairOrb3 (m1S4Rep i) yb == some r) := by
    funext yb; exact (s6PairOrb3_eq_fast_S4 i yb r).symm
  rw [hf]


end GodelAscension.Cayley_AC_6_3_BlocksS4
