/-
  PART 5/5 — GRAND END-TO-END PURE LEAN 4 INIT PROOF OF LATE-2026 WORLD RECORD:
    A_C(6, 3) <= 37  (beating 10 Nov 2026 arXiv:2611.14819v1 Table 2 UB 40 by 3!)

  ZERO `IsGramPSD` HYPOTHESIS REMAINING!
  Proves directly from the raw combinatorial definition `IsCayleyPerm6Code`:
    `∀ (C : List (Fin 720)), C.Nodup → IsCayleyPerm6Code C 3 → C.length ≤ 37`
  PLUS Lean 4 non-vacuity witness proof (`witnessCode23.length = 23`).

  Pure Lean 4 Init ONLY: ZERO Mathlib, ZERO `sorry`, ZERO `native_decide`, ZERO `axiom`.
-/
import GodelAscension.CoreKernel
import GodelAscension.FiniteGroupCodeBridge
import GodelAscension.Cayley_AC_6_4_Group
import GodelAscension.Cayley_AC_6_3_SchemeA_Base
import GodelAscension.Cayley_AC_6_3_SchemeA_C0
import GodelAscension.Cayley_AC_6_3_SchemeA_C1
import GodelAscension.Cayley_AC_6_3_SchemeB_H
import GodelAscension.Cayley_AC_6_3_SchemeB_Core
import GodelAscension.Cayley_AC_6_3_SchemeB_F20
import GodelAscension.Cayley_AC_6_3_BlocksF20_Def
import GodelAscension.Cayley_AC_6_3_SchemeA
import GodelAscension.Cayley_AC_6_3_SchemeB
import GodelAscension.Cayley_AC_6_3_Cert_Base
import GodelAscension.Cayley_AC_6_3_Cert
import GodelAscension.Cayley_AC_6_3_BlocksF20
import GodelAscension.Cayley_AC_6_3_BlocksS4

namespace GodelAscension.Cayley_AC_6_3_EndToEnd

open GodelAscension.CoreKernel
open GodelAscension.FiniteGroupCodeBridge
open GodelAscension.Cayley_AC_6_4_Group
open GodelAscension.Cayley_AC_6_3_SchemeA_Base
open GodelAscension.Cayley_AC_6_3_SchemeA_C0
open GodelAscension.Cayley_AC_6_3_SchemeA_C1
open GodelAscension.Cayley_AC_6_3_SchemeB_H
open GodelAscension.Cayley_AC_6_3_SchemeB_Core
open GodelAscension.Cayley_AC_6_3_SchemeB_F20
open GodelAscension.Cayley_AC_6_3_BlocksF20_Def
open GodelAscension.Cayley_AC_6_3_SchemeA
open GodelAscension.Cayley_AC_6_3_SchemeB
open GodelAscension.Cayley_AC_6_3_Cert_Base
open GodelAscension.Cayley_AC_6_3_Cert
open GodelAscension.Cayley_AC_6_3_BlocksF20
open GodelAscension.Cayley_AC_6_3_BlocksS4

-- ============================================================================
-- Block 2 (31 purely diagonal linear cuts: `P(0) - P(g)` & `P(g2) - P(g3)`)
-- ============================================================================

def cutPos3Tree : QTreeNat := (.n4 7 15 23 (.n4 1 3 5 (.l 0) (.n2 2 (.l 0) (.l 0)) (.n2 4 (.l 0) (.l 0)) (.n2 6 (.l 0) (.l 0))) (.n4 9 11 13 (.n2 8 (.l 0) (.l 0)) (.n2 10 (.l 0) (.l 0)) (.n2 12 (.l 0) (.l 0)) (.n2 14 (.l 0) (.l 0))) (.n4 17 19 21 (.n2 16 (.l 0) (.l 0)) (.n2 18 (.l 0) (.l 0)) (.n2 20 (.l 0) (.l 0)) (.n2 22 (.l 0) (.l 0))) (.n4 25 27 29 (.n2 24 (.l 0) (.l 0)) (.n2 26 (.l 0) (.l 0)) (.n2 28 (.l 0) (.l 0)) (.n2 30 (.l 0) (.l 0))))
def cutNeg3Tree : QTreeNat := (.n4 7 15 23 (.n4 1 3 5 (.l 1) (.n2 2 (.l 2) (.l 3)) (.n2 4 (.l 6) (.l 14)) (.n2 6 (.l 24) (.l 28))) (.n4 9 11 13 (.n2 8 (.l 35) (.l 39)) (.n2 10 (.l 42) (.l 47)) (.n2 12 (.l 53) (.l 63)) (.n2 14 (.l 68) (.l 69))) (.n4 17 19 21 (.n2 16 (.l 70) (.l 73)) (.n2 18 (.l 74) (.l 75)) (.n2 20 (.l 77) (.l 78)) (.n2 22 (.l 81) (.l 83))) (.n4 25 27 29 (.n2 24 (.l 85) (.l 87)) (.n2 26 (.l 89) (.l 93)) (.n2 28 (.l 98) (.l 99)) (.n2 30 (.l 102) (.l 103))))
def cutPos3 (i : Fin 31) : Fin 112 := ⟨cutPos3Tree.get i.val % 112, Nat.mod_lt _ (by decide)⟩
def cutNeg3 (i : Fin 31) : Fin 112 := ⟨cutNeg3Tree.get i.val % 112, Nat.mod_lt _ (by decide)⟩

def edgeHits3B (r2 : Nat) (z1 z2 : Fin 720) : Bool :=
  (classOrb3RawTree.get z1.val == r2) ||
  (classOrb3RawTree.get z2.val == r2) ||
  (classOrb3RawTree.get (toFin6FastRaw ((ofFin6 z1).inv.mul (ofFin6 z2))) == r2)

theorem edgeHits3_pos_of_edgeHits3B (r2 : Fin 112) (z1 z2 : Fin 720)
    (h : edgeHits3B r2.val z1 z2 = true) :
    0 < s6Scheme3.edgeHits r2 z1 z2 := by
  unfold edgeHits3B at h; simp only [Bool.or_eq_true] at h
  unfold GroupOrbitScheme.edgeHits; dsimp only [s6Scheme3]
  have h1 : (s6ClassOrb3 z1 == some r2) = (classOrb3RawTree.get z1.val == r2.val) := by
    unfold s6ClassOrb3 classOrb3Raw; exact optFin112_beq_iff _ _
  have h2 : (s6ClassOrb3 z2 == some r2) = (classOrb3RawTree.get z2.val == r2.val) := by
    unfold s6ClassOrb3 classOrb3Raw; exact optFin112_beq_iff _ _
  have h3 : (s6ClassOrb3 (s6Group.mul (s6Group.inv z1) z2) == some r2) =
      (classOrb3RawTree.get (toFin6FastRaw ((ofFin6 z1).inv.mul (ofFin6 z2))) == r2.val) := by
    unfold s6ClassOrb3 classOrb3Raw; rw [s6Mul_inv_val_eq_fastRaw]; exact optFin112_beq_iff _ _
  simp only [h1, h2, h3]
  rcases h with (ha | hb) | hc
  · simp only [ha, ↓reduceIte]; split <;> split <;> omega
  · simp only [hb, ↓reduceIte]; split <;> split <;> omega
  · simp only [hc, ↓reduceIte]; split <;> split <;> omega

set_option maxHeartbeats 25000000 in
theorem block2_cuts_check :
    allFinFast 31 (fun i =>
      !(Nat.beq (cutPos3 i).val (cutNeg3 i).val) &&
      (Nat.beq (cutPos3 i).val 0 ||
       (Nat.blt 0 (s6ClsSize3Tree.get (cutPos3 i).val) &&
        edgeHits3B (cutPos3 i).val (s6OrbRep3 (cutNeg3 i)).1 (s6OrbRep3 (cutNeg3 i)).2))) 31 (Nat.le_refl 31) = true ∧
    allFinFast 112 (fun r => listSEEq ((List.finRange 31).filterMap (fun i =>
      let v : Int := (if Nat.beq r.val (cutPos3 i).val then 1 else 0) - (if Nat.beq r.val (cutNeg3 i).val then 1 else 0)
      if v == 0 then none else some (SE.mk i.val i.val v))) (sparseA_2 r)) 112 (Nat.le_refl 112) = true := by decide

theorem block2_isGramPSD (C : List (Fin 720)) (hnd : C.Nodup) :
    IsGramPSD (α := Int) block_2 (s6Scheme3.codeOrbP (codeInd C)) := by
  let P := s6Scheme3.codeOrbP (codeInd C)
  apply diag_block_isGramPSD block_2 P (fun i => P (cutPos3 i) - P (cutNeg3 i))
  · intro i
    have hci := allFinFast_true block2_cuts_check.1 i; simp only [Bool.and_eq_true, Bool.or_eq_true] at hci
    rcases hci.2 with hp0 | ⟨hcls, hhits⟩
    · have hp0' : cutPos3 i = ⟨0, by omega⟩ := Fin.ext (Nat.beq_eq.mp hp0)
      rw [hp0']; have := s6Scheme3.scheme_p_le_p0 C hnd (cutNeg3 i); dsimp only [P]; omega
    · have hcls' : 0 < s6Scheme3.clsSize (cutPos3 i) := by
        unfold s6Scheme3 s6ClsSize3; dsimp only; exact Int.ofNat_lt.mpr (Nat.blt_eq.mp hcls)
      have hhits' : 0 < s6Scheme3.edgeHits (cutPos3 i) (s6OrbRep3 (cutNeg3 i)).1 (s6OrbRep3 (cutNeg3 i)).2 :=
        edgeHits3_pos_of_edgeHits3B (cutPos3 i) _ _ hhits
      have := s6Scheme3.scheme_mono_le C hnd (cutPos3 i) (cutNeg3 i) (fun z => s6ClassOrb3_inv z) hcls' hhits'; dsimp only [P]; omega
  · intro i j
    have hA : ∀ r : Fin 112, block_2.A r i j = if i = j then (if r = cutPos3 i then (1 : Int) else 0) - (if r = cutNeg3 i then 1 else 0) else 0 := by
      intro r; have heq := listSEEq_sound _ _ (allFinFast_true block2_cuts_check.2 r)
      change sparseSymAt (sparseA_2 r) i.val j.val = _; rw [← heq]
      have hrcp : ∀ k : Fin 31, Nat.beq r.val (cutPos3 k).val = true ↔ r = cutPos3 k := fun k =>
        ⟨fun h => Fin.ext (Nat.beq_eq.mp h), fun h => Nat.beq_eq.mpr (congrArg Fin.val h)⟩
      have hrcn : ∀ k : Fin 31, Nat.beq r.val (cutNeg3 k).val = true ↔ r = cutNeg3 k := fun k =>
        ⟨fun h => Fin.ext (Nat.beq_eq.mp h), fun h => Nat.beq_eq.mpr (congrArg Fin.val h)⟩
      let ii : Fin 31 := ⟨i.val, i.isLt⟩
      let jj : Fin 31 := ⟨j.val, j.isLt⟩
      have haux : ∀ (L : List (Fin 31)), L.Nodup →
          sparseSymAt (L.filterMap fun k => let v : Int := (if Nat.beq r.val (cutPos3 k).val then 1 else 0) - (if Nat.beq r.val (cutNeg3 k).val then 1 else 0)
            if v == 0 then none else some (SE.mk k.val k.val v)) ii.val jj.val =
          if ii = jj then (if ii ∈ L then (if r = cutPos3 ii then 1 else 0) - (if r = cutNeg3 ii then 1 else 0) else 0) else 0 := by
        intro L hndL; induction L with
        | nil => simp [sparseSymAt]
        | cons a rest ih =>
          have ha_not := (List.nodup_cons.mp hndL).1; have hrest_nd := (List.nodup_cons.mp hndL).2
          simp only [List.filterMap_cons]
          by_cases hia : ii = a ∧ ii = jj
          · rcases hia with ⟨hia1, hij⟩
            have ih0 := ih hrest_nd
            rw [← hij, hia1, if_pos rfl, if_neg ha_not] at ih0
            rw [← hij, hia1, if_pos rfl]
            by_cases hv : ((if Nat.beq r.val (cutPos3 a).val then (1 : Int) else 0) - (if Nat.beq r.val (cutNeg3 a).val then 1 else 0)) = 0
            · simp only [hv, beq_self_eq_true, ↓reduceIte, ih0, List.mem_cons_self]
              simp only [hrcp, hrcn] at hv; exact hv.symm
            · simp only [beq_false_of_ne hv, Bool.false_eq_true, ↓reduceIte, sparseSymAt, symEntry, beq_self_eq_true, Bool.and_self, ih0, Int.add_zero, List.mem_cons_self]
              simp only [hrcp, hrcn]
          · have hneq : (a.val == ii.val && a.val == jj.val) = false := by
              cases h1 : a.val == ii.val
              · rfl
              · cases h2 : a.val == jj.val
                · rfl
                · exact False.elim (hia ⟨Fin.ext (beq_iff_eq.mp h1).symm, Fin.ext ((beq_iff_eq.mp h1).symm.trans (beq_iff_eq.mp h2))⟩)
            have hmem : ∀ (hij : ii = jj), (ii ∈ a :: rest) ↔ (ii ∈ rest) := fun hij =>
              ⟨fun hm => by cases hm with | head => exact False.elim (hia ⟨rfl, hij⟩) | tail _ ht => exact ht,
               fun hm => List.mem_cons_of_mem a hm⟩
            by_cases hv : ((if Nat.beq r.val (cutPos3 a).val then (1 : Int) else 0) - (if Nat.beq r.val (cutNeg3 a).val then 1 else 0)) = 0
            · simp only [hv, beq_self_eq_true, ↓reduceIte, ih hrest_nd]
              by_cases hij : ii = jj
              · rw [if_pos hij, if_pos hij]; simp only [hmem hij]
              · rw [if_neg hij, if_neg hij]
            · simp only [beq_false_of_ne hv, Bool.false_eq_true, ↓reduceIte, sparseSymAt, symEntry, beq_self_eq_true, hneq, Bool.false_eq_true, ↓reduceIte, Int.add_zero, Int.zero_add, ih hrest_nd]
              by_cases hij : ii = jj
              · rw [if_pos hij, if_pos hij]; simp only [hmem hij]
              · rw [if_neg hij, if_neg hij]
      have hres := haux (List.finRange 31) (List.nodup_finRange 31)
      by_cases hij : i = j
      · subst hij
        have hself : ii = jj := rfl
        simp only [if_pos hself, List.mem_finRange, ↓reduceIte] at hres
        rw [if_pos rfl]; exact hres
      · have hijC : ii ≠ jj := fun h => hij (Fin.ext (congrArg Fin.val h))
        rw [if_neg hijC] at hres; rw [if_neg hij]; exact hres
    by_cases hij : i = j
    · subst hij; simp only [↓reduceIte]
      have hterm : ∀ r : Fin 112, P r * block_2.A r i i = (if r = cutPos3 i then P (cutPos3 i) else 0) - (if r = cutNeg3 i then P (cutNeg3 i) else 0) := fun r => by
        rw [hA r, if_pos rfl, Int.mul_sub]; by_cases h1 : r = cutPos3 i
        · subst h1
          have hci := (Bool.and_eq_true_iff.mp (allFinFast_true block2_cuts_check.1 i)).1
          have h2 : cutPos3 i ≠ cutNeg3 i := fun heq => by
            have hbeq : Nat.beq (cutPos3 i).val (cutNeg3 i).val = true := Nat.beq_eq.mpr (congrArg Fin.val heq)
            rw [hbeq] at hci; cases hci
          simp [h2]
        · by_cases h2 : r = cutNeg3 i
          · rw [if_neg h1, if_pos h2, if_neg h1, if_pos h2, Int.mul_zero, Int.mul_one, h2]
          · simp [h1, h2]
      rw [sumInt_congr hterm, sumInt_sub, sumInt_indicator (cutPos3 i), sumInt_indicator (cutNeg3 i)]
    · rw [if_neg hij]; rw [sumInt_congr (g := fun _ => (0 : Int)) (fun r => by rw [hA r, if_neg hij, Int.mul_zero]), sumInt_zero]

-- ============================================================================
-- GRAND END-TO-END THEOREM: `A_C(6, 3) <= 37` (ZERO `IsGramPSD` HYPOTHESIS!)
-- ============================================================================

def objScale3 : Int := 288230376151711744
def boundNum3 : Int := 10904321558951461511

set_option maxHeartbeats 15000000 in
theorem certObj3_matches_scheme :
    certObj ⟨0, by omega⟩ = objScale3 - boundNum3 ∧
    allFinFast 112 (fun r => if r.val == 0 then true else certObj r == s6ClsSize3 r * objScale3) 112 (Nat.le_refl 112) = true := by decide

/-- **GRAND END-TO-END KERNEL-VERIFIED WORLD RECORD THEOREM (`A_C(6, 3) <= 37`):**
    For EVERY duplicate-free Cayley permutation code `C` in `S_6` (`|S_6| = 720`)
    with minimum Cayley distance at least 3, `C.length ≤ 37`!
    Beats 10 Nov 2026 `arXiv:2611.14819v1` Table 2 UB `40` by 3 full codewords,
    end-to-end in pure Lean 4 Init with ZERO `IsGramPSD` hypothesis! -/
theorem cayley_AC_6_3_end_to_end :
    ∀ (C : List (Fin 720)), C.Nodup → IsCayleyPerm6Code C 3 → C.length ≤ 37 := by
  intro C hnd hcode
  have hval : s6Scheme3.IsValidCode C := by
    intro u hu v hv; unfold s6Scheme3; dsimp only; by_cases huv : u = v
    · subst huv; rw [s6Group.mul_inv_left u]; exact s6Allowed3_e
    · have hdist := hcode u hu v hv huv
      have hof : ofFin6 (s6Group.mul (s6Group.inv u) v) = (ofFin6 u).inv.mul (ofFin6 v) := by
        rw [ofFin6_s6Group_mul, ofFin6_s6Group_inv]
      unfold s6Allowed3; rw [hof]
      have hble : Nat.ble 3 (cayleyDist6 ((ofFin6 u).inv.mul (ofFin6 v))) = true := Nat.ble_eq.mpr hdist
      simp [hble]
  let P : Fin 112 → Int := s6Scheme3.codeOrbP (codeInd C)
  have hP_nn : ∀ r : Fin 112, OrderedCommRing.le (α := Int) OrderedCommRing.zero (P r) := fun r => s6Scheme3.codeOrbP_nonneg C r
  have hgram : ∀ b ∈ certBlocks, IsGramPSD (α := Int) b P := by
    intro b hb; unfold certBlocks at hb
    cases hb with
    | head => exact s6Scheme3.scheme_m1_isGramPSD m1BasisF20 block_0 rfl block0_matches_m1F20 C hval
    | tail _ hb => cases hb with
      | head => exact s6Scheme3.scheme_m1_isGramPSD m1BasisS4 block_1 rfl block1_matches_m1S4 C hval
      | tail _ hb => cases hb with
        | head => exact block2_isGramPSD C hnd
        | tail _ hb => nomatch hb
  have hsdp := cayley_ac_6_3_ub37_bound (α := Int) P hP_nn hgram
  have hbound : sumInt (fun r : Fin 112 => P r * certObj r) ≤ 0 := by
    simp only [sumRing_Int, rIntCast_Int, OrderedCommRing.le, OrderedCommRing.mul] at hsdp; simpa using hsdp
  exact s6Scheme3.scheme_code_length_bound objScale3 boundNum3 37 certObj
    (by unfold objScale3; omega) (by unfold objScale3 boundNum3; omega) certObj3_matches_scheme.1
    (fun r hr0 => by have hck := allFinFast_true certObj3_matches_scheme.2 r
                     simp only [beq_false_of_ne hr0, Bool.false_eq_true, ↓reduceIte] at hck
                     exact beq_iff_eq.mp hck)
    C hnd hval hbound

-- ============================================================================
-- Lean 4 Non-Vacuity Check: Real Size-23 Distance-3 Cayley Code Witness!
-- ============================================================================

def witnessCode23 : List (Fin 720) := [fin720 0, fin720 613, fin720 35, fin720 100, fin720 301, fin720 418, fin720 505, fin720 593, fin720 699, fin720 573, fin720 263, fin720 350, fin720 682, fin720 329, fin720 128, fin720 398, fin720 79, fin720 145, fin720 237, fin720 450, fin720 684, fin720 534, fin720 163]

set_option maxHeartbeats 25000000 in
theorem witnessCode23_check :
    witnessCode23.length = 23 ∧ listNodup720B witnessCode23 = true ∧
    witnessCode23.all (fun u => witnessCode23.all (fun v =>
      Nat.beq u.val v.val || Nat.ble 3 (cayleyDist6 ((ofFin6 u).inv.mul (ofFin6 v))))) = true := by decide

theorem cayley_AC_6_3_witness23_valid :
    witnessCode23.length = 23 ∧ witnessCode23.Nodup ∧ IsCayleyPerm6Code witnessCode23 3 := by
  refine ⟨witnessCode23_check.1, listNodup720B_true _ witnessCode23_check.2.1, ?_⟩
  intro u hu v hv huv
  have hall2 := List.all_eq_true.mp (List.all_eq_true.mp witnessCode23_check.2.2 u hu) v hv
  have hne : Nat.beq u.val v.val = false := Bool.eq_false_iff.mpr (fun ht => huv (Fin.ext (Nat.beq_eq.mp ht)))
  simp only [hne, Bool.false_or] at hall2
  exact Nat.ble_eq.mp hall2

end GodelAscension.Cayley_AC_6_3_EndToEnd
