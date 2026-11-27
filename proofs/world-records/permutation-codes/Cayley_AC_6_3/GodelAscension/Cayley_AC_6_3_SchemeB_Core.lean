import GodelAscension.CoreKernel
import GodelAscension.FiniteGroupCodeBridge
import GodelAscension.Cayley_AC_6_4_Group
import GodelAscension.Cayley_AC_6_3_SchemeA_Base
import GodelAscension.Cayley_AC_6_3_SchemeA_C0
import GodelAscension.Cayley_AC_6_3_SchemeA_C1
import GodelAscension.Cayley_AC_6_3_SchemeA
import GodelAscension.Cayley_AC_6_3_SchemeB_H
import GodelAscension.Cayley_AC_6_3_SchemeB_T0
import GodelAscension.Cayley_AC_6_3_SchemeB_T1
import GodelAscension.Cayley_AC_6_3_SchemeB_T2
import GodelAscension.Cayley_AC_6_3_SchemeB_T3

namespace GodelAscension.Cayley_AC_6_3_SchemeB_Core

open GodelAscension.CoreKernel
open GodelAscension.FiniteGroupCodeBridge
open GodelAscension.Cayley_AC_6_4_Group
open GodelAscension.Cayley_AC_6_3_SchemeA_Base
open GodelAscension.Cayley_AC_6_3_SchemeA_C0
open GodelAscension.Cayley_AC_6_3_SchemeA_C1
open GodelAscension.Cayley_AC_6_3_SchemeA
open GodelAscension.Cayley_AC_6_3_SchemeB_H
open GodelAscension.Cayley_AC_6_3_SchemeB_T0
open GodelAscension.Cayley_AC_6_3_SchemeB_T1
open GodelAscension.Cayley_AC_6_3_SchemeB_T2
open GodelAscension.Cayley_AC_6_3_SchemeB_T3

theorem trans3_all (k : Fin 8) : checkTrans3K k = true := by
  rcases k with ⟨kv, hkv⟩; match kv, hkv with
  | 0, _ => exact trans3_k0 | 1, _ => exact trans3_k1 | 2, _ => exact trans3_k2 | 3, _ => exact trans3_k3 | 4, _ => exact trans3_k4 | 5, _ => exact trans3_k5 | 6, _ => exact trans3_k6 | 7, _ => exact trans3_k7

theorem s6_s3Act3_conj (h : Fin 720) (s : Fin 6) (z1 z2 : Fin 720) :
    s6Group.s3Act s (s6Group.conj h z1) (s6Group.conj h z2) =
    (s6Group.conj h (s6Group.s3Act s z1 z2).1, s6Group.conj h (s6Group.s3Act s z1 z2).2) := by
  rcases s with ⟨sv, hs⟩; match sv, hs with
  | 0, _ | 1, _ => rfl | 2, _ | 3, _ | 4, _ | 5, _ => simp only [FinGroup.s3Act, s6Group.conj_inv, s6Group.conj_mul]

theorem s6Orb3_transitive (r : Fin 112) (z1 z2 : Fin 720) (hp : s6PairOrb3 z1 z2 = some r) :
    ∃ (g : Fin 720) (s : Fin 6),
      (s6Group.conj g (s6Group.s3Act s z1 z2).1, s6Group.conj g (s6Group.s3Act s z1 z2).2) = s6OrbRep3 r := by
  cases hco : s6ClassOrb3 z1 with
  | none => unfold s6PairOrb3 at hp; simp [hco] at hp
  | some r1 =>
    have hr := s6ClassOrb3_lt8_and_rep z1 r1 hco
    let h := conjToClassRep3 z1; let y := s6Group.conj h z2; let k : Fin 8 := ⟨r1.val, hr.1⟩
    have hred : redPairOrb3 k y = some r := by rw [← s6PairOrb3_at_clsRep k y, ← hr.2, s6PairOrb3_conj]; exact hp
    have hraw_eq : redPairOrb3RawNat k.val y.val = r.val := beq_iff_eq.mp (by
      have := optFin112_beq_iff (redPairOrb3RawNat k.val y.val) r
      change (redPairOrb3 k y == some r) = _ at this
      rw [hred] at this; exact this.symm.trans (beq_self_eq_true _))
    have hck := allFinFast_true (trans3_all k) y; dsimp only at hck; rw [hraw_eq] at hck
    rw [if_pos (Nat.blt_eq.mpr r.isLt)] at hck
    have ⟨hw1, hw2⟩ := Bool.and_eq_true_iff.mp hck
    refine ⟨s6Group.mul (redWit3G k y) h, redWit3S k y, ?_⟩
    rw [← s6Group.conj_conj, ← s6Group.conj_conj]
    have hs3 := s6_s3Act3_conj h (redWit3S k y) z1 z2
    have h1 := congrArg Prod.fst hs3; have h2 := congrArg Prod.snd hs3; dsimp only at h1 h2
    rw [← h1, ← h2, hr.2]
    have hp3 := ofFin6_s3Act3 (redWit3S k y) (s6ClsRep3 ⟨r1.val, by omega⟩) y
    have hp3a := congrArg Prod.fst hp3; have hp3b := congrArg Prod.snd hp3; dsimp only at hp3a hp3b
    exact Prod.ext (ofFin6_inj _ _ (by rw [ofFin6_s6Conj, hp3a]; exact (Perm6.beq_iff_eq _ _).mp hw1))
                   (ofFin6_inj _ _ (by rw [ofFin6_s6Conj, hp3b]; exact (Perm6.beq_iff_eq _ _).mp hw2))

def s6Scheme3 : GroupOrbitScheme 720 112 where
  grp := s6Group
  hN := by omega
  hG := by omega
  allowed := s6Allowed3; classOrb := s6ClassOrb3; pairOrb := s6PairOrb3
  orbRep := s6OrbRep3; orbPairSize := s6OrbPairSize3; orbWeight := s6OrbWeight3
  clsRep := s6ClsRep3; clsSize := s6ClsSize3
  allowed_e := s6Allowed3_e; allowed_inv := s6Allowed3_inv; allowed_conj := s6Allowed3_conj
  classOrb_e := s6ClassOrb3_e; classOrb_some_iff := s6ClassOrb3_some_iff
  classOrb_conj := s6ClassOrb3_conj; classOrb_eq_zero_iff := s6ClassOrb3_eq_zero_iff
  classOrb_transitive := s6ClassOrb3_transitive; clsSize_eq := s6ClsSize3_eq
  pairOrb_some_iff := s6PairOrb3_some_iff; pairOrb_conj := s6PairOrb3_conj
  pairOrb_s3 := s6PairOrb3_s3; pairOrb_eq_zero_iff := s6PairOrb3_eq_zero_iff
  pairOrb_e_right := s6PairOrb3_e_right; pairOrb_e_left := s6PairOrb3_e_left
  pairOrb_diag := s6PairOrb3_diag; pairOrb_only_degen_of_cls := s6PairOrb3_only_degen_of_cls
  orbPairSize_pos := fun r => by
    have h := allFinFast_true orbPairSize3_sum_check r; simp only [Bool.and_eq_true] at h
    have hpos := Nat.blt_eq.mp h.1.2; unfold s6OrbPairSize3; exact Int.ofNat_lt.mpr hpos
  orbPairSize_eq := s6OrbPairSize3_eq
  orbWeight_nonneg := fun r => by unfold s6OrbWeight3; exact Int.ofNat_nonneg _
  orbWeight_mul := fun r => by
    have h := allFinFast_true orbPairSize3_sum_check r; simp only [Bool.and_eq_true] at h
    have hmul := beq_iff_eq.mp h.2; unfold s6OrbPairSize3 s6OrbWeight3
    have h1 : Int.ofNat (s6OrbPairSize3Tree.get r.val) * Int.ofNat (s6OrbWeight3Tree.get r.val) =
              Int.ofNat (s6OrbPairSize3Tree.get r.val * s6OrbWeight3Tree.get r.val) := rfl
    rw [h1, hmul]; rfl
  orb_transitive := s6Orb3_transitive


-- ============================================================================
-- Subgroup `F20` Basis Orbit Families (`n_k=45`, `M1 d=37`, `M2 d=44`)
-- ============================================================================


end GodelAscension.Cayley_AC_6_3_SchemeB_Core
