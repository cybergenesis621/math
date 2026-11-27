import GodelAscension.CoreKernel
import GodelAscension.FiniteGroupCodeBridge
import GodelAscension.Cayley_AC_6_4_Group
import GodelAscension.Cayley_AC_6_3_SchemeA_Base
import GodelAscension.Cayley_AC_6_3_SchemeA_C0

namespace GodelAscension.Cayley_AC_6_3_SchemeA_C1

open GodelAscension.CoreKernel
open GodelAscension.FiniteGroupCodeBridge
open GodelAscension.Cayley_AC_6_4_Group
open GodelAscension.Cayley_AC_6_3_SchemeA_Base
open GodelAscension.Cayley_AC_6_3_SchemeA_C0

set_option maxRecDepth 4000 in set_option maxHeartbeats 15000000 in theorem cent3_k5_p1_s0 : checkCent3K1Slice ⟨5, by omega⟩ 0 180 (by omega) = true := by decide
set_option maxRecDepth 4000 in set_option maxHeartbeats 15000000 in theorem cent3_k5_p1_s1 : checkCent3K1Slice ⟨5, by omega⟩ 180 180 (by omega) = true := by decide
set_option maxRecDepth 4000 in set_option maxHeartbeats 15000000 in theorem cent3_k5_p1_s2 : checkCent3K1Slice ⟨5, by omega⟩ 360 180 (by omega) = true := by decide
set_option maxRecDepth 4000 in set_option maxHeartbeats 15000000 in theorem cent3_k5_p1_s3 : checkCent3K1Slice ⟨5, by omega⟩ 540 180 (by omega) = true := by decide
set_option maxRecDepth 4000 in set_option maxHeartbeats 15000000 in theorem cent3_k5_p2_s0 : checkCent3K2Slice ⟨5, by omega⟩ 0 180 (by omega) = true := by decide
set_option maxRecDepth 4000 in set_option maxHeartbeats 15000000 in theorem cent3_k5_p2_s1 : checkCent3K2Slice ⟨5, by omega⟩ 180 180 (by omega) = true := by decide
set_option maxRecDepth 4000 in set_option maxHeartbeats 15000000 in theorem cent3_k5_p2_s2 : checkCent3K2Slice ⟨5, by omega⟩ 360 180 (by omega) = true := by decide
set_option maxRecDepth 4000 in set_option maxHeartbeats 15000000 in theorem cent3_k5_p2_s3 : checkCent3K2Slice ⟨5, by omega⟩ 540 180 (by omega) = true := by decide
theorem cent3_k5 : checkCent3K ⟨5, by omega⟩ = true := by
  unfold checkCent3K
  exact Bool.and_eq_true_iff.mpr ⟨allFinFast_720_of_slices4 cent3_k5_p1_s0 cent3_k5_p1_s1 cent3_k5_p1_s2 cent3_k5_p1_s3, allFinFast_720_of_slices4 cent3_k5_p2_s0 cent3_k5_p2_s1 cent3_k5_p2_s2 cent3_k5_p2_s3⟩
set_option maxRecDepth 4000 in set_option maxHeartbeats 15000000 in theorem cent3_k6_p1_s0 : checkCent3K1Slice ⟨6, by omega⟩ 0 180 (by omega) = true := by decide
set_option maxRecDepth 4000 in set_option maxHeartbeats 15000000 in theorem cent3_k6_p1_s1 : checkCent3K1Slice ⟨6, by omega⟩ 180 180 (by omega) = true := by decide
set_option maxRecDepth 4000 in set_option maxHeartbeats 15000000 in theorem cent3_k6_p1_s2 : checkCent3K1Slice ⟨6, by omega⟩ 360 180 (by omega) = true := by decide
set_option maxRecDepth 4000 in set_option maxHeartbeats 15000000 in theorem cent3_k6_p1_s3 : checkCent3K1Slice ⟨6, by omega⟩ 540 180 (by omega) = true := by decide
set_option maxRecDepth 4000 in set_option maxHeartbeats 15000000 in theorem cent3_k6_p2_s0 : checkCent3K2Slice ⟨6, by omega⟩ 0 180 (by omega) = true := by decide
set_option maxRecDepth 4000 in set_option maxHeartbeats 15000000 in theorem cent3_k6_p2_s1 : checkCent3K2Slice ⟨6, by omega⟩ 180 180 (by omega) = true := by decide
set_option maxRecDepth 4000 in set_option maxHeartbeats 15000000 in theorem cent3_k6_p2_s2 : checkCent3K2Slice ⟨6, by omega⟩ 360 180 (by omega) = true := by decide
set_option maxRecDepth 4000 in set_option maxHeartbeats 15000000 in theorem cent3_k6_p2_s3 : checkCent3K2Slice ⟨6, by omega⟩ 540 180 (by omega) = true := by decide
theorem cent3_k6 : checkCent3K ⟨6, by omega⟩ = true := by
  unfold checkCent3K
  exact Bool.and_eq_true_iff.mpr ⟨allFinFast_720_of_slices4 cent3_k6_p1_s0 cent3_k6_p1_s1 cent3_k6_p1_s2 cent3_k6_p1_s3, allFinFast_720_of_slices4 cent3_k6_p2_s0 cent3_k6_p2_s1 cent3_k6_p2_s2 cent3_k6_p2_s3⟩
set_option maxRecDepth 4000 in set_option maxHeartbeats 15000000 in theorem cent3_k7_p1_s0 : checkCent3K1Slice ⟨7, by omega⟩ 0 180 (by omega) = true := by decide
set_option maxRecDepth 4000 in set_option maxHeartbeats 15000000 in theorem cent3_k7_p1_s1 : checkCent3K1Slice ⟨7, by omega⟩ 180 180 (by omega) = true := by decide
set_option maxRecDepth 4000 in set_option maxHeartbeats 15000000 in theorem cent3_k7_p1_s2 : checkCent3K1Slice ⟨7, by omega⟩ 360 180 (by omega) = true := by decide
set_option maxRecDepth 4000 in set_option maxHeartbeats 15000000 in theorem cent3_k7_p1_s3 : checkCent3K1Slice ⟨7, by omega⟩ 540 180 (by omega) = true := by decide
set_option maxRecDepth 4000 in set_option maxHeartbeats 15000000 in theorem cent3_k7_p2_s0 : checkCent3K2Slice ⟨7, by omega⟩ 0 180 (by omega) = true := by decide
set_option maxRecDepth 4000 in set_option maxHeartbeats 15000000 in theorem cent3_k7_p2_s1 : checkCent3K2Slice ⟨7, by omega⟩ 180 180 (by omega) = true := by decide
set_option maxRecDepth 4000 in set_option maxHeartbeats 15000000 in theorem cent3_k7_p2_s2 : checkCent3K2Slice ⟨7, by omega⟩ 360 180 (by omega) = true := by decide
set_option maxRecDepth 4000 in set_option maxHeartbeats 15000000 in theorem cent3_k7_p2_s3 : checkCent3K2Slice ⟨7, by omega⟩ 540 180 (by omega) = true := by decide
theorem cent3_k7 : checkCent3K ⟨7, by omega⟩ = true := by
  unfold checkCent3K
  exact Bool.and_eq_true_iff.mpr ⟨allFinFast_720_of_slices4 cent3_k7_p1_s0 cent3_k7_p1_s1 cent3_k7_p1_s2 cent3_k7_p1_s3, allFinFast_720_of_slices4 cent3_k7_p2_s0 cent3_k7_p2_s1 cent3_k7_p2_s2 cent3_k7_p2_s3⟩

theorem cent3_k_all (k : Fin 8) (hk : k.val ≠ 0) : checkCent3K k = true := by
  rcases k with ⟨kv, hkv⟩; match kv, hkv with
  | 0, _ => exact False.elim (hk rfl) | 1, _ => exact cent3_k1 | 2, _ => exact cent3_k2 | 3, _ => exact cent3_k3 | 4, _ => exact cent3_k4 | 5, _ => exact cent3_k5 | 6, _ => exact cent3_k6 | 7, _ => exact cent3_k7

theorem redPairOrb3_cent_inv (k : Fin 8) (c y : Fin 720)
    (hc : s6Group.conj c (s6ClsRep3 ⟨k.val, by omega⟩) = s6ClsRep3 ⟨k.val, by omega⟩) :
    redPairOrb3 k (s6Group.conj c y) = redPairOrb3 k y := by
  by_cases hk0 : k.val = 0
  · have hke : k = ⟨0, by omega⟩ := Fin.ext hk0; rw [hke]; exact s6ClassOrb3_conj c y
  · have hck := Bool.and_eq_true_iff.mp (cent3_k_all k hk0)
    have hcm := allFinFast_true hck.1 c
    have hpc : ((ofFin6 c).conj (ofFin6 (s6ClsRep3 ⟨k.val, by omega⟩))).beq (ofFin6 (s6ClsRep3 ⟨k.val, by omega⟩)) = true :=
      (Perm6.beq_iff_eq _ _).mpr (by rw [← ofFin6_s6Conj, hc])
    dsimp only at hcm; rw [if_pos hpc] at hcm
    have hw : evalCent3Code k 10 (cent3WordCode k c) = c :=
      ofFin6_inj _ _ ((ofFin6_evalCent3Code k 10 _).trans ((Perm6.beq_iff_eq _ _).mp hcm))
    have haux : ∀ (fuel code : Nat) (z : Fin 720), redPairOrb3 k (s6Group.conj (evalCent3Code k fuel code) z) = redPairOrb3 k z := by
      intro fuel; induction fuel with
      | zero => intro code z; simp only [evalCent3Code, s6Group.conj_e_left]
      | succ f ih =>
        intro code z; unfold evalCent3Code
        by_cases h1 : (code == 0) = true
        · simp only [h1, ↓reduceIte, s6Group.conj_e_left]
        · simp only [h1, Bool.false_eq_true, ↓reduceIte]
          by_cases h2 : (code % 4 == 1) = true
          · simp only [h2, ↓reduceIte]; rw [← s6Group.conj_conj]
            have h0 := allFinFast_true hck.2 (s6Group.conj (evalCent3Code k f (code / 4)) z)
            simp only [Bool.and_eq_true] at h0
            unfold redPairOrb3 redPairOrb3Raw; rw [s6Conj_val_eq_fastRaw, beq_iff_eq.mp h0.1.1]; exact ih (code / 4) z
          · simp only [h2, Bool.false_eq_true, ↓reduceIte]
            by_cases h3 : (code % 4 == 2) = true
            · simp only [h3, ↓reduceIte]; rw [← s6Group.conj_conj]
              have h0 := allFinFast_true hck.2 (s6Group.conj (evalCent3Code k f (code / 4)) z)
              simp only [Bool.and_eq_true] at h0
              unfold redPairOrb3 redPairOrb3Raw; rw [s6Conj_val_eq_fastRaw, beq_iff_eq.mp h0.1.2]; exact ih (code / 4) z
            · simp only [h3, Bool.false_eq_true, ↓reduceIte]; rw [← s6Group.conj_conj]
              have h0 := allFinFast_true hck.2 (s6Group.conj (evalCent3Code k f (code / 4)) z)
              simp only [Bool.and_eq_true] at h0
              unfold redPairOrb3 redPairOrb3Raw; rw [s6Conj_val_eq_fastRaw, beq_iff_eq.mp h0.2]; exact ih (code / 4) z
    rw [← hw]; exact haux 10 (cent3WordCode k c) y

theorem s6PairOrb3_conj (g z1 z2 : Fin 720) :
    s6PairOrb3 (s6Group.conj g z1) (s6Group.conj g z2) = s6PairOrb3 z1 z2 := by
  unfold s6PairOrb3; rw [s6ClassOrb3_conj g z1]
  cases hco : s6ClassOrb3 z1 with
  | none => rfl
  | some r1 =>
    have hr1 := s6ClassOrb3_lt8_and_rep z1 r1 hco
    have hr2 := s6ClassOrb3_lt8_and_rep (s6Group.conj g z1) r1 ((s6ClassOrb3_conj g z1).trans hco)
    simp only [hr1.1, ↓reduceDIte]
    let h1 := conjToClassRep3 z1; let h2 := conjToClassRep3 (s6Group.conj g z1)
    let c := s6Group.mul (s6Group.mul h2 g) (s6Group.inv h1)
    have hcc : s6Group.conj c (s6ClsRep3 ⟨r1.val, by omega⟩) = s6ClsRep3 ⟨r1.val, by omega⟩ := by
      have hrep : s6ClsRep3 ⟨r1.val, by omega⟩ = s6ClsRep3 r1 := by congr 1
      rw [hrep]
      calc s6Group.conj c (s6ClsRep3 r1)
          = s6Group.conj h2 (s6Group.conj g (s6Group.conj (s6Group.inv h1) (s6ClsRep3 r1))) := by
              dsimp only [c]; rw [← s6Group.conj_conj, ← s6Group.conj_conj]
        _ = s6Group.conj h2 (s6Group.conj g z1) := by rw [← hr1.2, s6Group.conj_inv_left]
        _ = s6ClsRep3 r1 := hr2.2
    have hy : s6Group.conj h2 (s6Group.conj g z2) = s6Group.conj c (s6Group.conj h1 z2) := by
      dsimp only [c]; rw [← s6Group.conj_conj, s6Group.conj_inv_left, ← s6Group.conj_conj]
    rw [hy]; exact redPairOrb3_cent_inv ⟨r1.val, hr1.1⟩ c (s6Group.conj h1 z2) hcc

theorem s6ClassOrb3_clsRep_check :
    allFinFast 8 (fun k => classOrb3Raw (s6ClsRep3 ⟨k.val, by omega⟩) == k.val) 8 (Nat.le_refl 8) = true := by decide

theorem s6PairOrb3_at_clsRep (k : Fin 8) (y : Fin 720) :
    s6PairOrb3 (s6ClsRep3 ⟨k.val, by omega⟩) y = redPairOrb3 k y := by
  have hco_ck : s6ClassOrb3 (s6ClsRep3 ⟨k.val, by omega⟩) = some ⟨k.val, by omega⟩ :=
    beq_iff_eq.mp (by unfold s6ClassOrb3; rw [optFin112_beq_iff]; exact allFinFast_true s6ClassOrb3_clsRep_check k)
  unfold s6PairOrb3; rw [hco_ck]; simp only [k.isLt, ↓reduceDIte]
  exact redPairOrb3_cent_inv k (conjToClassRep3 (s6ClsRep3 ⟨k.val, by omega⟩)) y (s6ClassOrb3_lt8_and_rep _ _ hco_ck).2

def checkRedProps3K (k : Fin 8) : Bool :=
  let ck := s6ClsRep3 ⟨k.val, by omega⟩
  let ckP := ofFin6 ck; let ckInv := s6Group.inv ck; let ckInvP := ckP.inv
  allFinFast 720 (fun y =>
    let yP := ofFin6 y
    let diffRaw := toFin6FastRaw (ckInvP.mul yP)
    let diff := fin720 diffRaw
    let orbRaw := redPairOrb3RawNat k.val y.val
    let orbSome := Nat.blt orbRaw 112
    (orbSome == (Nat.blt (classOrb3Raw y) 8 && Nat.blt (classOrb3RawTree.get diffRaw) 8)) &&
    ((orbRaw == 0) == ((k.val == 0) && (y.val == 0))) &&
    (s6PairOrb3RawFast y ck == orbRaw) &&
    (s6PairOrb3RawFast ckInv diff == orbRaw) &&
    (if orbSome && !(orbRaw == 0) && !(s6ClsSize3Tree.get orbRaw == 0) then
       ((ck.val == 0) && (classOrb3Raw y == orbRaw)) ||
       ((y.val == 0) && (classOrb3Raw ck == orbRaw)) ||
       ((ck.val == y.val) && (classOrb3Raw ck == orbRaw))
     else true)) 720 (Nat.le_refl 720)

def checkRedProps3Slice (k : Fin 8) (lo cnt : Nat) (hk : lo + cnt ≤ 720) : Bool :=
  let ck := s6ClsRep3 ⟨k.val, by omega⟩
  let ckP := ofFin6 ck; let ckInv := s6Group.inv ck; let ckInvP := ckP.inv
  allFinSlice 720 (fun y =>
    let yP := ofFin6 y
    let diffRaw := toFin6FastRaw (ckInvP.mul yP)
    let diff := fin720 diffRaw
    let orbRaw := redPairOrb3RawNat k.val y.val
    let orbSome := Nat.blt orbRaw 112
    (orbSome == (Nat.blt (classOrb3Raw y) 8 && Nat.blt (classOrb3RawTree.get diffRaw) 8)) &&
    ((orbRaw == 0) == ((k.val == 0) && (y.val == 0))) &&
    (s6PairOrb3RawFast y ck == orbRaw) &&
    (s6PairOrb3RawFast ckInv diff == orbRaw) &&
    (if orbSome && !(orbRaw == 0) && !(s6ClsSize3Tree.get orbRaw == 0) then
       ((ck.val == 0) && (classOrb3Raw y == orbRaw)) ||
       ((y.val == 0) && (classOrb3Raw ck == orbRaw)) ||
       ((ck.val == y.val) && (classOrb3Raw ck == orbRaw))
     else true)) lo cnt hk


end GodelAscension.Cayley_AC_6_3_SchemeA_C1
