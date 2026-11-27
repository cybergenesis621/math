import GodelAscension.CoreKernel
import GodelAscension.FiniteGroupCodeBridge
import GodelAscension.Cayley_AC_6_4_Group
import GodelAscension.Cayley_AC_6_3_SchemeA_Base
import GodelAscension.Cayley_AC_6_3_SchemeA_C0
import GodelAscension.Cayley_AC_6_3_SchemeA_C1
import GodelAscension.Cayley_AC_6_3_SchemeA_R0
import GodelAscension.Cayley_AC_6_3_SchemeA_R1
import GodelAscension.Cayley_AC_6_3_SchemeA_R2
import GodelAscension.Cayley_AC_6_3_SchemeA_R3
import GodelAscension.Cayley_AC_6_3_SchemeA_R4
import GodelAscension.Cayley_AC_6_3_SchemeA_R5
import GodelAscension.Cayley_AC_6_3_SchemeA_R6
import GodelAscension.Cayley_AC_6_3_SchemeA_R7

namespace GodelAscension.Cayley_AC_6_3_SchemeA

open GodelAscension.CoreKernel
open GodelAscension.FiniteGroupCodeBridge
open GodelAscension.Cayley_AC_6_4_Group
open GodelAscension.Cayley_AC_6_3_SchemeA_Base
open GodelAscension.Cayley_AC_6_3_SchemeA_C0
open GodelAscension.Cayley_AC_6_3_SchemeA_C1
open GodelAscension.Cayley_AC_6_3_SchemeA_R0
open GodelAscension.Cayley_AC_6_3_SchemeA_R1
open GodelAscension.Cayley_AC_6_3_SchemeA_R2
open GodelAscension.Cayley_AC_6_3_SchemeA_R3
open GodelAscension.Cayley_AC_6_3_SchemeA_R4
open GodelAscension.Cayley_AC_6_3_SchemeA_R5
open GodelAscension.Cayley_AC_6_3_SchemeA_R6
open GodelAscension.Cayley_AC_6_3_SchemeA_R7

theorem redProps3_all (k : Fin 8) : checkRedProps3K k = true := by
  rcases k with ⟨kv, hkv⟩; match kv, hkv with
  | 0, _ => exact redProps3_k0 | 1, _ => exact redProps3_k1 | 2, _ => exact redProps3_k2 | 3, _ => exact redProps3_k3 | 4, _ => exact redProps3_k4 | 5, _ => exact redProps3_k5 | 6, _ => exact redProps3_k6 | 7, _ => exact redProps3_k7

theorem s6Allowed3_eq_blt8 (z : Fin 720) : s6Allowed3 z = Nat.blt (classOrb3Raw z) 8 := by
  have h := allFinFast_true allowed3_classOrb_check1.2.2 z
  unfold allowed3ClassOrbPred1 at h; simp only [Bool.and_eq_true, Bool.or_eq_true] at h
  rw [← beq_iff_eq.mp h.1.1.1.1.1]
  rcases h.2 with h8 | hG
  · have hlt : classOrb3Raw z < 8 := Nat.blt_eq.mp h8
    rw [h8, Nat.blt_eq.mpr (by omega : classOrb3Raw z < 112)]
  · have heq : classOrb3Raw z = 112 := beq_iff_eq.mp hG
    rw [heq]; rfl

theorem s6PairOrb3_some_iff (z1 z2 : Fin 720) :
    (s6PairOrb3 z1 z2).isSome = (s6Allowed3 z1 && s6Allowed3 z2 && s6Allowed3 (s6Group.mul (s6Group.inv z1) z2)) := by
  cases hco : s6ClassOrb3 z1 with
  | none => have ha1 : s6Allowed3 z1 = false := by rw [← s6ClassOrb3_some_iff z1, hco]; rfl
            unfold s6PairOrb3; simp [hco, ha1]
  | some r1 =>
    have ha1 : s6Allowed3 z1 = true := by rw [← s6ClassOrb3_some_iff z1, hco]; rfl
    have hr := s6ClassOrb3_lt8_and_rep z1 r1 hco
    let h := conjToClassRep3 z1; let y := s6Group.conj h z2; let k : Fin 8 := ⟨r1.val, hr.1⟩
    have hp : s6PairOrb3 z1 z2 = redPairOrb3 k y := by rw [← s6PairOrb3_conj h z1 z2, hr.2]; exact s6PairOrb3_at_clsRep k y
    rw [hp, ha1, Bool.true_and]; unfold redPairOrb3 redPairOrb3Raw; rw [optFin112_isSome_eq_blt]
    have hck := allFinFast_true (redProps3_all k) y; simp only [Bool.and_eq_true] at hck
    rw [beq_iff_eq.mp hck.1.1.1.1, ← s6Allowed3_eq_blt8, ← s6Mul_inv_val_eq_fastRaw]
    have hd : classOrb3RawTree.get (s6Group.mul (s6Group.inv (s6ClsRep3 ⟨r1.val, by omega⟩)) y).val =
              classOrb3Raw (s6Group.mul (s6Group.inv (s6ClsRep3 ⟨r1.val, by omega⟩)) y) := rfl
    rw [hd, ← s6Allowed3_eq_blt8, s6Allowed3_conj h z2]
    have hre : s6ClsRep3 ⟨r1.val, by omega⟩ = s6Group.conj h z1 := hr.2.symm
    rw [hre]; dsimp only [y]; rw [← s6Group.conj_inv, ← s6Group.conj_mul, s6Allowed3_conj]

theorem s6PairOrb3_swap (z1 z2 : Fin 720) : s6PairOrb3 z2 z1 = s6PairOrb3 z1 z2 := by
  by_cases h1 : s6Allowed3 z1 = true
  · have hsome : (s6ClassOrb3 z1).isSome = true := by rw [s6ClassOrb3_some_iff]; exact h1
    cases hco : s6ClassOrb3 z1 with
    | none => simp [hco] at hsome
    | some r1 =>
      have hr := s6ClassOrb3_lt8_and_rep z1 r1 hco
      let h := conjToClassRep3 z1; let y := s6Group.conj h z2; let k : Fin 8 := ⟨r1.val, hr.1⟩
      rw [← s6PairOrb3_conj h z2 z1, ← s6PairOrb3_conj h z1 z2, hr.2, s6PairOrb3_at_clsRep k y, s6PairOrb3_eq_optFast]
      have hck := allFinFast_true (redProps3_all k) y; simp only [Bool.and_eq_true] at hck
      exact congrArg optFin112 (beq_iff_eq.mp hck.1.1.2)
  · have ha1 := Bool.eq_false_iff.mpr h1
    have hnone1 : (s6PairOrb3 z1 z2).isSome = false := by rw [s6PairOrb3_some_iff, ha1]; rfl
    have hnone2 : (s6PairOrb3 z2 z1).isSome = false := by rw [s6PairOrb3_some_iff, ha1, Bool.and_false, Bool.false_and]
    cases hp1 : s6PairOrb3 z1 z2 with
    | some _ => simp [hp1] at hnone1
    | none => cases hp2 : s6PairOrb3 z2 z1 with | some _ => simp [hp2] at hnone2 | none => rfl

theorem s6PairOrb3_s2 (z1 z2 : Fin 720) :
    s6PairOrb3 (s6Group.inv z1) (s6Group.mul (s6Group.inv z1) z2) = s6PairOrb3 z1 z2 := by
  by_cases h1 : s6Allowed3 z1 = true
  · have hsome : (s6ClassOrb3 z1).isSome = true := by rw [s6ClassOrb3_some_iff]; exact h1
    cases hco : s6ClassOrb3 z1 with
    | none => simp [hco] at hsome
    | some r1 =>
      have hr := s6ClassOrb3_lt8_and_rep z1 r1 hco
      let h := conjToClassRep3 z1; let y := s6Group.conj h z2; let k : Fin 8 := ⟨r1.val, hr.1⟩
      rw [← s6PairOrb3_conj h (s6Group.inv z1) _, ← s6PairOrb3_conj h z1 z2,
          s6Group.conj_inv, s6Group.conj_mul, s6Group.conj_inv, hr.2, s6PairOrb3_at_clsRep k y, s6PairOrb3_eq_optFast]
      have hck := allFinFast_true (redProps3_all k) y; simp only [Bool.and_eq_true] at hck
      have h2 := beq_iff_eq.mp hck.1.2
      rw [fin720_eq_mul_inv] at h2
      exact congrArg optFin112 h2
  · have ha1 := Bool.eq_false_iff.mpr h1
    have ha1i : s6Allowed3 (s6Group.inv z1) = false := by rw [s6Allowed3_inv, ha1]
    have hnone1 : (s6PairOrb3 z1 z2).isSome = false := by rw [s6PairOrb3_some_iff, ha1]; rfl
    have hnone2 : (s6PairOrb3 (s6Group.inv z1) (s6Group.mul (s6Group.inv z1) z2)).isSome = false := by rw [s6PairOrb3_some_iff, ha1i]; rfl
    cases hp1 : s6PairOrb3 z1 z2 with
    | some _ => simp [hp1] at hnone1
    | none => cases hp2 : s6PairOrb3 (s6Group.inv z1) (s6Group.mul (s6Group.inv z1) z2) with | some _ => simp [hp2] at hnone2 | none => rfl

theorem s6PairOrb3_s3 (s : Fin 6) (z1 z2 : Fin 720) :
    s6PairOrb3 (s6Group.s3Act s z1 z2).1 (s6Group.s3Act s z1 z2).2 = s6PairOrb3 z1 z2 := by
  rcases s with ⟨sv, hs⟩; match sv, hs with
  | 0, _ => rfl | 1, _ => exact s6PairOrb3_swap z1 z2 | 2, _ => exact s6PairOrb3_s2 z1 z2
  | 3, _ => simp only [FinGroup.s3Act]; rw [s6PairOrb3_swap, s6PairOrb3_s2]
  | 4, _ => simp only [FinGroup.s3Act]; rw [s6PairOrb3_s2, s6PairOrb3_swap]
  | 5, _ => simp only [FinGroup.s3Act]; rw [s6PairOrb3_swap, s6PairOrb3_s2, s6PairOrb3_swap]

theorem s6PairOrb3_eq_zero_iff (z1 z2 : Fin 720) :
    s6PairOrb3 z1 z2 = some ⟨0, by omega⟩ ↔ z1 = s6Group.e ∧ z2 = s6Group.e := by
  constructor
  · intro hp; cases hco : s6ClassOrb3 z1 with
    | none => unfold s6PairOrb3 at hp; simp [hco] at hp
    | some r1 =>
      have hr := s6ClassOrb3_lt8_and_rep z1 r1 hco
      let h := conjToClassRep3 z1; let y := s6Group.conj h z2; let k : Fin 8 := ⟨r1.val, hr.1⟩
      have hp' : redPairOrb3 k y = some ⟨0, by omega⟩ := by rw [← s6PairOrb3_at_clsRep k y, ← hr.2, s6PairOrb3_conj]; exact hp
      have hraw0 : (redPairOrb3RawNat k.val y.val == 0) = true := by
        have := optFin112_beq_iff (redPairOrb3RawNat k.val y.val) ⟨0, by omega⟩
        change (redPairOrb3 k y == some ⟨0, by omega⟩) = _ at this
        rw [hp'] at this; exact this.symm.trans (beq_self_eq_true _)
      have hck := allFinFast_true (redProps3_all k) y; simp only [Bool.and_eq_true] at hck
      have heq0 := beq_iff_eq.mp hck.1.1.1.2
      rw [hraw0] at heq0
      have ⟨hk0, hy0⟩ := Bool.and_eq_true_iff.mp heq0.symm
      have hz1 : z1 = s6Group.e := (s6ClassOrb3_eq_zero_iff z1).mp (by rw [hco]; congr 1; exact Fin.ext (beq_iff_eq.mp hk0))
      have hy_e : y = s6Group.e := Fin.ext (beq_iff_eq.mp hy0)
      have hz2 : z2 = s6Group.e := by have := congrArg (s6Group.conj (s6Group.inv h)) hy_e; rw [s6Group.conj_inv_left, s6Group.conj_e_right] at this; exact this
      exact ⟨hz1, hz2⟩
  · rintro ⟨h1, h2⟩; subst h1; subst h2
    have he : s6ClsRep3 ⟨0, by omega⟩ = s6Group.e := rfl
    have h0 := s6PairOrb3_at_clsRep ⟨0, by omega⟩ s6Group.e
    rw [he] at h0; rw [h0]; exact s6ClassOrb3_e

theorem s6PairOrb3_e_right (z : Fin 720) : s6PairOrb3 s6Group.e z = s6ClassOrb3 z := by
  have he : s6ClsRep3 ⟨0, by omega⟩ = s6Group.e := rfl; rw [← he, s6PairOrb3_at_clsRep ⟨0, by omega⟩ z]; rfl
theorem s6PairOrb3_e_left (z : Fin 720) : s6PairOrb3 z s6Group.e = s6ClassOrb3 z := by rw [s6PairOrb3_swap, s6PairOrb3_e_right]
theorem s6PairOrb3_diag (z : Fin 720) : s6PairOrb3 z z = s6ClassOrb3 z := by rw [← s6PairOrb3_s2 z z, s6Group.mul_inv_left, s6PairOrb3_e_left, s6ClassOrb3_inv]

theorem s6PairOrb3_only_degen_of_cls (r : Fin 112) (z1 z2 : Fin 720)
    (hr0 : r.val ≠ 0) (hcls : 0 < s6ClsSize3 r) (hp : s6PairOrb3 z1 z2 = some r) :
    (z1 = s6Group.e ∧ s6ClassOrb3 z2 = some r) ∨ (z2 = s6Group.e ∧ s6ClassOrb3 z1 = some r) ∨ (z1 = z2 ∧ s6ClassOrb3 z1 = some r) := by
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
    have hck := (Bool.and_eq_true_iff.mp (allFinFast_true (redProps3_all k) y)).2
    rw [hraw_eq] at hck
    have hbltG : Nat.blt r.val 112 = true := Nat.blt_eq.mpr r.isLt
    have hne0 : (r.val == 0) = false := beq_false_of_ne hr0
    have hcsz_ne : (s6ClsSize3Tree.get r.val == 0) = false := beq_false_of_ne (by
      unfold s6ClsSize3 at hcls; have hlt := Int.ofNat_lt.mp hcls; omega)
    simp only [hbltG, hne0, hcsz_ne, Bool.not_false, Bool.and_self, ↓reduceIte, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hck
    have hre_z1 : s6ClsRep3 ⟨r1.val, by omega⟩ = s6Group.conj h z1 := hr.2.symm
    rcases hck with (⟨ha, hb⟩ | ⟨ha, hb⟩) | ⟨ha, hb⟩
    · left
      have hck_e : s6ClsRep3 ⟨r1.val, by omega⟩ = s6Group.e := Fin.ext ha
      rw [hre_z1] at hck_e
      have hz1 : z1 = s6Group.e := by have := congrArg (s6Group.conj (s6Group.inv h)) hck_e; rw [s6Group.conj_inv_left, s6Group.conj_e_right] at this; exact this
      have hco_y : s6ClassOrb3 y = some r := beq_iff_eq.mp (by unfold s6ClassOrb3; rw [optFin112_beq_iff]; exact beq_iff_eq.mpr hb)
      rw [s6ClassOrb3_conj h z2] at hco_y; exact ⟨hz1, hco_y⟩
    · right; left
      have hy_e : y = s6Group.e := Fin.ext ha
      have hz2 : z2 = s6Group.e := by have := congrArg (s6Group.conj (s6Group.inv h)) hy_e; rw [s6Group.conj_inv_left, s6Group.conj_e_right] at this; exact this
      have hco_ck : s6ClassOrb3 (s6ClsRep3 ⟨r1.val, by omega⟩) = some r := beq_iff_eq.mp (by unfold s6ClassOrb3; rw [optFin112_beq_iff]; exact beq_iff_eq.mpr hb)
      rw [hre_z1, s6ClassOrb3_conj h z1, hco] at hco_ck; exact ⟨hz2, hco_ck⟩
    · right; right
      have hck_y : s6ClsRep3 ⟨r1.val, by omega⟩ = y := Fin.ext ha
      rw [hre_z1] at hck_y
      have hz12 : z1 = z2 := by have := congrArg (s6Group.conj (s6Group.inv h)) hck_y; rw [s6Group.conj_inv_left, s6Group.conj_inv_left] at this; exact this
      have hco_ck : s6ClassOrb3 (s6ClsRep3 ⟨r1.val, by omega⟩) = some r := beq_iff_eq.mp (by unfold s6ClassOrb3; rw [optFin112_beq_iff]; exact beq_iff_eq.mpr hb)
      rw [hre_z1, s6ClassOrb3_conj h z1, hco] at hco_ck; exact ⟨hz12, hco_ck⟩


end GodelAscension.Cayley_AC_6_3_SchemeA
