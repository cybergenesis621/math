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

namespace GodelAscension.Cayley_AC_6_3_BlocksF20_Def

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

-- ============================================================================
-- Universal Upper-Triangle `SE` Per-Row Exact Matching Lemmas (Pure Lean Init!)
-- ============================================================================

def seEq (a b : SE) : Bool := (a.r == b.r) && (a.c == b.c) && (a.v == b.v)

theorem seEq_iff (a b : SE) : seEq a b = true ↔ a = b := by
  cases a; cases b; unfold seEq
  simp only [Bool.and_eq_true, beq_iff_eq]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩; subst h1; subst h2; subst h3; rfl
  · intro h; cases h; exact ⟨⟨rfl, rfl⟩, rfl⟩

def listSEEq : List SE → List SE → Bool
  | [], [] => true
  | x :: xs, y :: ys => seEq x y && listSEEq xs ys
  | _, _ => false

theorem listSEEq_sound : ∀ L1 L2 : List SE, listSEEq L1 L2 = true → L1 = L2
  | [], [], _ => rfl
  | x :: xs, y :: ys, h => by
    unfold listSEEq at h; have ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp h
    rw [(seEq_iff x y).mp h1, listSEEq_sound xs ys h2]
  | [], _ :: _, h => by cases h
  | _ :: _, [], h => by cases h

theorem symEntry_zero_of_upper_ne_row (e : SE) (hrc : e.r ≤ e.c) (a b : Nat) (hab : a ≤ b) (hne : e.r ≠ a) :
    symEntry e a b = 0 := by
  unfold symEntry
  have h1 : (e.r == a && e.c == b) = false := by rw [beq_false_of_ne hne]; rfl
  rw [h1]; simp only [Bool.false_eq_true, ↓reduceIte, Int.zero_add]
  by_cases heq : (e.r == e.c) = true
  · simp [heq]
  · simp only [heq, Bool.false_eq_true, ↓reduceIte]
    have hlt : e.r < e.c := by have hne' : e.r ≠ e.c := fun h => heq (beq_iff_eq.mpr h); omega
    have h2 : (e.c == a && e.r == b) = false := by
      cases hc : (e.c == a)
      · rfl
      · cases hr : (e.r == b)
        · rfl
        · have hc' := beq_iff_eq.mp hc; have hr' := beq_iff_eq.mp hr; omega
    simp [h2]

theorem sparseSymAt_filter_row_le (L : List SE) (hU : L.all (fun e => Nat.ble e.r e.c) = true)
    (a b : Nat) (hab : a ≤ b) :
    sparseSymAt (L.filter fun e => e.r == a) a b = sparseSymAt L a b := by
  induction L with
  | nil => rfl
  | cons e rest ih =>
    simp only [List.all_cons, Bool.and_eq_true] at hU
    have hrc : e.r ≤ e.c := Nat.ble_eq.mp hU.1
    simp only [List.filter_cons]
    by_cases hra : e.r = a
    · subst hra; simp [sparseSymAt, ih hU.2]
    · simp only [beq_false_of_ne hra, Bool.false_eq_true, ↓reduceIte, sparseSymAt, ih hU.2]
      rw [symEntry_zero_of_upper_ne_row e hrc a b hab hra, Int.zero_add]

theorem symEntry_zero_of_upper_not_col (e : SE) (hrc : e.r ≤ e.c) (a b : Nat) (hba : b < a)
    (hnot : (e.c == a && !(e.r == a)) = false) :
    symEntry e a b = 0 := by
  unfold symEntry
  have h1 : (e.r == a && e.c == b) = false := by
    cases hr : (e.r == a)
    · rfl
    · cases hc : (e.c == b)
      · rfl
      · have hr' := beq_iff_eq.mp hr; have hc' := beq_iff_eq.mp hc; omega
  rw [h1]; simp only [Bool.false_eq_true, ↓reduceIte, Int.zero_add]
  by_cases heq : (e.r == e.c) = true
  · simp [heq]
  · simp only [heq, Bool.false_eq_true, ↓reduceIte]
    have hne_rc : e.r ≠ e.c := fun h => heq (beq_iff_eq.mpr h)
    have h2 : (e.c == a && e.r == b) = false := by
      cases hc : (e.c == a)
      · rfl
      · have hca : e.c = a := beq_iff_eq.mp hc
        have hra : e.r ≠ a := fun h => hne_rc (h.trans hca.symm)
        rw [hc, beq_false_of_ne hra] at hnot; simp at hnot
    simp [h2]

theorem sparseSymAt_filter_col_lt (L : List SE) (hU : L.all (fun e => Nat.ble e.r e.c) = true)
    (a b : Nat) (hba : b < a) :
    sparseSymAt (L.filter fun e => e.c == a && !(e.r == a)) a b = sparseSymAt L a b := by
  induction L with
  | nil => rfl
  | cons e rest ih =>
    simp only [List.all_cons, Bool.and_eq_true] at hU
    have hrc : e.r ≤ e.c := Nat.ble_eq.mp hU.1
    simp only [List.filter_cons]
    cases hcond : (e.c == a && !(e.r == a))
    · simp only [Bool.false_eq_true, ↓reduceIte, sparseSymAt, ih hU.2]
      rw [symEntry_zero_of_upper_not_col e hrc a b hba hcond, Int.zero_add]
    · simp only [↓reduceIte, sparseSymAt, ih hU.2]

theorem sparseSymAt_upper_filterMap {d : Nat} (a : Nat) (F : Fin d → Int) (j : Fin d) (haj : a ≤ j.val) :
    sparseSymAt ((List.finRange d).filterMap fun b =>
      if Nat.blt b.val a then none else let v := F b; if v == 0 then none else some (SE.mk a b.val v)) a j.val = F j := by
  have haux : ∀ (L : List (Fin d)), L.Nodup →
      sparseSymAt (L.filterMap fun b =>
        if Nat.blt b.val a then none else let v := F b; if v == 0 then none else some (SE.mk a b.val v)) a j.val =
      if j ∈ L then F j else 0 := by
    intro L hnd; induction L with
    | nil => simp [sparseSymAt]
    | cons x xs ih =>
      have hx_not := (List.nodup_cons.mp hnd).1; have hxs_nd := (List.nodup_cons.mp hnd).2
      simp only [List.filterMap_cons]
      by_cases hxa : x.val < a
      · have hblt : Nat.blt x.val a = true := Nat.blt_eq.mpr hxa
        have hne : j ≠ x := fun h => by subst h; omega
        have hmem : j ∈ x :: xs ↔ j ∈ xs := ⟨fun h => by cases h with | head => exact False.elim (hne rfl) | tail _ ht => exact ht, fun h => List.mem_cons_of_mem x h⟩
        simp only [hblt, ↓reduceIte, hmem, ih hxs_nd]
      · have hblt : Nat.blt x.val a = false := Bool.eq_false_iff.mpr (fun ht => hxa (Nat.blt_eq.mp ht))
        simp only [hblt, Bool.false_eq_true, ↓reduceIte]
        by_cases hjx : j = x
        · subst hjx; have ih0 := ih hxs_nd; simp only [hx_not, ↓reduceIte] at ih0
          by_cases hv0 : F j = 0
          · simp only [hv0, beq_self_eq_true, ↓reduceIte, List.mem_cons_self, ih0]
          · simp only [beq_false_of_ne hv0, Bool.false_eq_true, ↓reduceIte, sparseSymAt, symEntry, beq_self_eq_true, Bool.and_self, ih0, List.mem_cons_self, Int.add_zero]
            by_cases hae : a = j.val
            · simp [hae]
            · simp [beq_false_of_ne hae, beq_false_of_ne (Ne.symm hae)]
        · have hmem : j ∈ x :: xs ↔ j ∈ xs := ⟨fun h => by cases h with | head => exact False.elim (hjx rfl) | tail _ ht => exact ht, fun h => List.mem_cons_of_mem x h⟩
          have hne_xj : x.val ≠ j.val := fun h => hjx (Fin.ext h.symm)
          by_cases hv0 : F x = 0
          · simp only [hv0, beq_self_eq_true, ↓reduceIte, hmem, ih hxs_nd]
          · simp only [beq_false_of_ne hv0, Bool.false_eq_true, ↓reduceIte, sparseSymAt, symEntry, beq_self_eq_true, beq_false_of_ne hne_xj, Bool.true_and, ih hxs_nd, hmem]
            by_cases hae : a = x.val
            · simp [hae]
            · have hgt : a < x.val := by omega
              have hne_xa : (x.val == a) = false := beq_false_of_ne (by omega)
              simp [beq_false_of_ne hae, hne_xa]
  rw [haux (List.finRange d) (List.nodup_finRange d), if_pos (List.mem_finRange j)]

theorem sparseSymAt_lower_filterMap {d : Nat} (a : Nat) (F : Fin d → Int) (j : Fin d) (hja : j.val < a) :
    sparseSymAt ((List.finRange d).filterMap fun b =>
      if Nat.blt b.val a then let v := F b; if v == 0 then none else some (SE.mk b.val a v) else none) a j.val = F j := by
  have haux : ∀ (L : List (Fin d)), L.Nodup →
      sparseSymAt (L.filterMap fun b =>
        if Nat.blt b.val a then let v := F b; if v == 0 then none else some (SE.mk b.val a v) else none) a j.val =
      if j ∈ L then F j else 0 := by
    intro L hnd; induction L with
    | nil => simp [sparseSymAt]
    | cons x xs ih =>
      have hx_not := (List.nodup_cons.mp hnd).1; have hxs_nd := (List.nodup_cons.mp hnd).2
      simp only [List.filterMap_cons]
      by_cases hxa : x.val < a
      · have hblt : Nat.blt x.val a = true := Nat.blt_eq.mpr hxa
        simp only [hblt, ↓reduceIte]
        have hne_xa : (x.val == a) = false := beq_false_of_ne (by omega)
        by_cases hjx : j = x
        · subst hjx; have ih0 := ih hxs_nd; simp only [hx_not, ↓reduceIte] at ih0
          by_cases hv0 : F j = 0
          · simp only [hv0, beq_self_eq_true, ↓reduceIte, List.mem_cons_self, ih0]
          · simp only [beq_false_of_ne hv0, Bool.false_eq_true, ↓reduceIte, sparseSymAt, symEntry, hne_xa, Bool.false_and, beq_self_eq_true, Bool.and_self, Bool.false_eq_true, ih0, List.mem_cons_self, Int.zero_add, Int.add_zero]
        · have hmem : j ∈ x :: xs ↔ j ∈ xs := ⟨fun h => by cases h with | head => exact False.elim (hjx rfl) | tail _ ht => exact ht, fun h => List.mem_cons_of_mem x h⟩
          have hne_xj : (x.val == j.val) = false := beq_false_of_ne (fun h => hjx (Fin.ext h.symm))
          by_cases hv0 : F x = 0
          · simp only [hv0, beq_self_eq_true, ↓reduceIte, hmem, ih hxs_nd]
          · simp only [beq_false_of_ne hv0, Bool.false_eq_true, ↓reduceIte, sparseSymAt, symEntry, hne_xa, Bool.false_and, beq_self_eq_true, hne_xj, Bool.true_and, Bool.false_eq_true, ih hxs_nd, hmem, Int.zero_add]
      · have hblt : Nat.blt x.val a = false := Bool.eq_false_iff.mpr (fun ht => hxa (Nat.blt_eq.mp ht))
        have hne : j ≠ x := fun h => by subst h; omega
        have hmem : j ∈ x :: xs ↔ j ∈ xs := ⟨fun h => by cases h with | head => exact False.elim (hne rfl) | tail _ ht => exact ht, fun h => List.mem_cons_of_mem x h⟩
        simp only [hblt, Bool.false_eq_true, ↓reduceIte, hmem, ih hxs_nd]
  rw [haux (List.finRange d) (List.nodup_finRange d), if_pos (List.mem_finRange j)]


-- Check upper-triangle invariant on sparseA_0
set_option maxHeartbeats 15000000 in
theorem b0_upper_ok :
    allFinFast 112 (fun r => (sparseA_0 r).all (fun e => Nat.ble e.r e.c)) 112 (Nat.le_refl 112) = true := by decide

-- ============================================================================
-- Block 0: `F20` M_1 (dim 37)
-- ============================================================================

def m1F20RowOrbs (a : Fin 37) : List (Fin 37 × List Nat) :=
  let rep := m1F20Rep a; let kRaw := classOrb3Raw rep; let hP := ofFin6 (conjToClassRep3 rep)
  (List.finRange 37).map fun b =>
    (b, (m1F20List b).map fun yb => if Nat.blt kRaw 8 then redPairOrb3RawNat kRaw (toFin6FastRaw (hP.conj (ofFin6 yb))) else 112)

def listCountNat (r : Nat) : List Nat → Nat
  | [] => 0
  | x :: xs => (if x == r then 1 else 0) + listCountNat r xs

theorem ofNat_listCountNat (r : Nat) : ∀ L : List Nat, Int.ofNat (listCountNat r L) = listCountInt L (fun o => o == r)
  | [] => rfl
  | x :: xs => by
    simp only [listCountNat, listCountInt_cons]
    cases (x == r) <;> simp [← ofNat_listCountNat r xs] <;> omega

def countPairsNat (r : Nat) : List (Nat × Nat) → Nat
  | [] => 0
  | (k, c) :: rest => (if k == r then c else 0) + countPairsNat r rest

def incPair (k : Nat) : List (Nat × Nat) → List (Nat × Nat)
  | [] => [(k, 1)]
  | (x, c) :: rest => if x == k then (x, c + 1) :: rest else (x, c) :: incPair k rest

def compressOrbs : List Nat → List (Nat × Nat)
  | [] => []
  | x :: xs => if Nat.blt x 112 then incPair x (compressOrbs xs) else compressOrbs xs

theorem countPairsNat_incPair (r k : Nat) :
    ∀ P : List (Nat × Nat), countPairsNat r (incPair k P) = (if k == r then 1 else 0) + countPairsNat r P
  | [] => by simp [incPair, countPairsNat]
  | (x, c) :: rest => by
    unfold incPair
    by_cases hxk : (x == k) = true
    · simp only [hxk, ↓reduceIte, countPairsNat]
      have hxke : x = k := beq_iff_eq.mp hxk
      subst hxke; cases (x == r) <;> simp <;> omega
    · simp only [hxk, Bool.false_eq_true, ↓reduceIte, countPairsNat, countPairsNat_incPair r k rest]
      omega

theorem countPairsNat_compressOrbs (r : Nat) (hr : r < 112) :
    ∀ L : List Nat, countPairsNat r (compressOrbs L) = listCountNat r L
  | [] => rfl
  | x :: xs => by
    unfold compressOrbs listCountNat
    by_cases hlt : x < 112
    · simp only [Nat.blt_eq.mpr hlt, ↓reduceIte, countPairsNat_incPair, countPairsNat_compressOrbs r hr xs]
    · have hbf : Nat.blt x 112 = false := Bool.eq_false_iff.mpr (fun ht => hlt (Nat.blt_eq.mp ht))
      have hne : (x == r) = false := beq_false_of_ne (by omega)
      simp only [hbf, Bool.false_eq_true, ↓reduceIte, hne, countPairsNat_compressOrbs r hr xs, Nat.zero_add]

theorem filterMap_upper_comp_eq_int {d : Nat} (sza : Int) (r : Fin 112) (a : Nat) :
    ∀ row : List (Fin d × List Nat),
      ((row.map fun (b, os) => (b, compressOrbs os)).filterMap fun (b, cp) =>
        if Nat.blt b.val a then none
        else let c := countPairsNat r.val cp; if Nat.beq c 0 then none else let v := sza * Int.ofNat c; if v == 0 then none else some (SE.mk a b.val v)) =
      (row.filterMap fun (b, orbs) =>
        if Nat.blt b.val a then none
        else let v := sza * listCountInt orbs (fun o => o == r.val); if v == 0 then none else some (SE.mk a b.val v))
  | [] => rfl
  | (b, orbs) :: rest => by
    simp only [List.map_cons, List.filterMap_cons, filterMap_upper_comp_eq_int sza r a rest, countPairsNat_compressOrbs r.val r.isLt orbs, ← ofNat_listCountNat r.val orbs]
    by_cases hlt : Nat.blt b.val a = true
    · simp [hlt]
    · simp only [hlt, Bool.false_eq_true, ↓reduceIte]
      by_cases hc : listCountNat r.val orbs = 0
      · simp [hc]
      · have hne : Nat.beq (listCountNat r.val orbs) 0 = false := Bool.eq_false_iff.mpr (fun ht => hc (Nat.beq_eq.mp ht))
        simp [hne]

theorem filterMap_lower_comp_eq_int {d : Nat} (sza : Int) (r : Fin 112) (a : Nat) :
    ∀ row : List (Fin d × List Nat),
      ((row.map fun (b, os) => (b, compressOrbs os)).filterMap fun (b, cp) =>
        if Nat.blt b.val a then
          let c := countPairsNat r.val cp; if Nat.beq c 0 then none else let v := sza * Int.ofNat c; if v == 0 then none else some (SE.mk b.val a v)
        else none) =
      (row.filterMap fun (b, orbs) =>
        if Nat.blt b.val a then
          let v := sza * listCountInt orbs (fun o => o == r.val); if v == 0 then none else some (SE.mk b.val a v)
        else none)
  | [] => rfl
  | (b, orbs) :: rest => by
    simp only [List.map_cons, List.filterMap_cons, filterMap_lower_comp_eq_int sza r a rest, countPairsNat_compressOrbs r.val r.isLt orbs, ← ofNat_listCountNat r.val orbs]
    by_cases hlt : Nat.blt b.val a = true
    · simp only [hlt, ↓reduceIte]
      by_cases hc : listCountNat r.val orbs = 0
      · simp [hc]
      · have hne : Nat.beq (listCountNat r.val orbs) 0 = false := Bool.eq_false_iff.mpr (fun ht => hc (Nat.beq_eq.mp ht))
        simp [hne]
    · simp [hlt]

def checkM1F20RowComp (a : Fin 37) (compCache : List (Fin 37 × List (Nat × Nat))) : Bool :=
  let sza := m1F20Size a
  allFinFast 112 (fun r =>
    let sp := sparseA_0 r
    let LU := compCache.filterMap fun (b, cp) =>
      if Nat.blt b.val a.val then none
      else let c := countPairsNat r.val cp; if Nat.beq c 0 then none else let v := sza * Int.ofNat c; if v == 0 then none else some (SE.mk a.val b.val v)
    let LL := compCache.filterMap fun (b, cp) =>
      if Nat.blt b.val a.val then
        let c := countPairsNat r.val cp; if Nat.beq c 0 then none else let v := sza * Int.ofNat c; if v == 0 then none else some (SE.mk b.val a.val v)
      else none
    listSEEq LU (sp.filter fun e => e.r == a.val) &&
    listSEEq LL (sp.filter fun e => e.c == a.val && !(e.r == a.val))) 112 (Nat.le_refl 112)

def checkM1F20Row (a : Fin 37) : Bool := checkM1F20RowComp a ((m1F20RowOrbs a).map fun (b, os) => (b, compressOrbs os))

end GodelAscension.Cayley_AC_6_3_BlocksF20_Def
