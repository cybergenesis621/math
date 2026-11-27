/-
  PART 1/4 OF END-TO-END PURE LEAN 4 INIT PROOF OF `A_C(6, 4) <= 19`:
  `S_6` Cayley metric, raw combinatorial code definition `IsCayleyPerm6Code`,
  `FinGroup 720` (`s6Group`), conjugacy classes, centralizer & `S_3`-invariance of `s6PairOrb`.

  Pure Lean 4 Init ONLY: ZERO Mathlib, ZERO `sorry`, ZERO `native_decide`, ZERO `axiom`.
-/
import GodelAscension.CoreKernel
import GodelAscension.FiniteGroupCodeBridge

namespace GodelAscension.Cayley_AC_6_4_Group

open GodelAscension.CoreKernel
open GodelAscension.FiniteGroupCodeBridge

-- ============================================================================
-- 0. Monomorphic 8-Wide `QTreeNat`, O(N) `allFinFast`, & Pure-Bool Helpers
-- ============================================================================

inductive QTreeNat where
  | l : Nat → QTreeNat
  | l8 : Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → QTreeNat
  | n2 : Nat → QTreeNat → QTreeNat → QTreeNat
  | n4 : Nat → Nat → Nat → QTreeNat → QTreeNat → QTreeNat → QTreeNat → QTreeNat

def QTreeNat.get : QTreeNat → Nat → Nat
  | .l a, _ => a
  | .l8 a0 a1 a2 a3 a4 a5 a6 a7, i =>
    match i % 8 with
    | 0 => a0 | 1 => a1 | 2 => a2 | 3 => a3 | 4 => a4 | 5 => a5 | 6 => a6 | _ => a7
  | .n2 m t0 t1, i => if Nat.blt i m then t0.get i else t1.get i
  | .n4 m1 m2 m3 t0 t1 t2 t3, i =>
    if Nat.blt i m2 then
      if Nat.blt i m1 then t0.get i else t1.get i
    else
      if Nat.blt i m3 then t2.get i else t3.get i

inductive QTree (α : Type) where
  | l : α → QTree α
  | n2 : Nat → QTree α → QTree α → QTree α
  | n4 : Nat → Nat → Nat → QTree α → QTree α → QTree α → QTree α → QTree α

def QTree.get {α : Type} : QTree α → Nat → α
  | .l a, _ => a
  | .n2 m t0 t1, i => if Nat.blt i m then t0.get i else t1.get i
  | .n4 m1 m2 m3 t0 t1 t2 t3, i =>
    if Nat.blt i m2 then
      if Nat.blt i m1 then t0.get i else t1.get i
    else
      if Nat.blt i m3 then t2.get i else t3.get i

def allFinFast (N : Nat) (f : Fin N → Bool) : (k : Nat) → k ≤ N → Bool
  | 0, _ => true
  | m + 1, hk => f ⟨m, hk⟩ && allFinFast N f m (Nat.le_of_succ_le hk)

theorem allFinFast_aux (N : Nat) (f : Fin N → Bool) :
    ∀ (k : Nat) (hk : k ≤ N), allFinFast N f k hk = true → ∀ (i : Fin N), i.val < k → f i = true
  | 0, _, _, _, hi => by omega
  | m + 1, hk, h, i, hi => by
    unfold allFinFast at h
    have h1 := Bool.and_eq_true_iff.mp h
    by_cases him : i.val = m
    · have hfeq : i = ⟨m, hk⟩ := Fin.ext him
      rw [hfeq]; exact h1.1
    · exact allFinFast_aux N f m (Nat.le_of_succ_le hk) h1.2 i (by omega)

theorem allFinFast_true {N : Nat} {f : Fin N → Bool}
    (h : allFinFast N f N (Nat.le_refl N) = true) (i : Fin N) : f i = true :=
  allFinFast_aux N f N (Nat.le_refl N) h i i.isLt

def allFinSlice (N : Nat) (f : Fin N → Bool) (lo : Nat) : (cnt : Nat) → lo + cnt ≤ N → Bool
  | 0, _ => true
  | m + 1, hk => f ⟨lo + m, by omega⟩ && allFinSlice N f lo m (by omega)

theorem allFinSlice_true {N : Nat} {f : Fin N → Bool} {lo cnt : Nat} {hk : lo + cnt ≤ N}
    (h : allFinSlice N f lo cnt hk = true) (i : Fin N) (hlo : lo ≤ i.val) (hhi : i.val < lo + cnt) :
    f i = true := by
  induction cnt with
  | zero => omega
  | succ m ih =>
    unfold allFinSlice at h; have h1 := Bool.and_eq_true_iff.mp h
    by_cases hlt : i.val < lo + m
    · exact ih h1.2 hlt
    · have heq : i = ⟨lo + m, by omega⟩ := Fin.ext (show i.val = lo + m by omega)
      rw [heq]; exact h1.1

theorem allFinFast_of_forall {N : Nat} {f : Fin N → Bool} (hall : ∀ i : Fin N, f i = true) :
    ∀ (k : Nat) (hk : k ≤ N), allFinFast N f k hk = true
  | 0, _ => rfl
  | m + 1, hk => by unfold allFinFast; rw [hall ⟨m, hk⟩, allFinFast_of_forall hall m (Nat.le_of_succ_le hk)]; rfl

theorem allFinFast_720_of_slices4 {f : Fin 720 → Bool}
    (h0 : allFinSlice 720 f 0 180 (by omega) = true)
    (h1 : allFinSlice 720 f 180 180 (by omega) = true)
    (h2 : allFinSlice 720 f 360 180 (by omega) = true)
    (h3 : allFinSlice 720 f 540 180 (by omega) = true) :
    allFinFast 720 f 720 (Nat.le_refl 720) = true := by
  apply allFinFast_of_forall; intro i
  by_cases c0 : i.val < 180
  · exact allFinSlice_true h0 i (by omega) c0
  · by_cases c1 : i.val < 360
    · exact allFinSlice_true h1 i (by omega) c1
    · by_cases c2 : i.val < 540
      · exact allFinSlice_true h2 i (by omega) c2
      · exact allFinSlice_true h3 i (by omega) i.isLt

theorem allFinFast_720_of_slices8 {f : Fin 720 → Bool}
    (h0 : allFinSlice 720 f 0 90 (by omega) = true)
    (h1 : allFinSlice 720 f 90 90 (by omega) = true)
    (h2 : allFinSlice 720 f 180 90 (by omega) = true)
    (h3 : allFinSlice 720 f 270 90 (by omega) = true)
    (h4 : allFinSlice 720 f 360 90 (by omega) = true)
    (h5 : allFinSlice 720 f 450 90 (by omega) = true)
    (h6 : allFinSlice 720 f 540 90 (by omega) = true)
    (h7 : allFinSlice 720 f 630 90 (by omega) = true) :
    allFinFast 720 f 720 (Nat.le_refl 720) = true := by
  apply allFinFast_of_forall; intro i
  by_cases c0 : i.val < 90
  · exact allFinSlice_true h0 i (by omega) c0
  · by_cases c1 : i.val < 180
    · exact allFinSlice_true h1 i (by omega) c1
    · by_cases c2 : i.val < 270
      · exact allFinSlice_true h2 i (by omega) c2
      · by_cases c3 : i.val < 360
        · exact allFinSlice_true h3 i (by omega) c3
        · by_cases c4 : i.val < 450
          · exact allFinSlice_true h4 i (by omega) c4
          · by_cases c5 : i.val < 540
            · exact allFinSlice_true h5 i (by omega) c5
            · by_cases c6 : i.val < 630
              · exact allFinSlice_true h6 i (by omega) c6
              · exact allFinSlice_true h7 i (by omega) i.isLt

def lookupAssocNat : List (Nat × Nat) → Nat → Nat
  | [], _ => 1
  | (k, v) :: rest, key => if k == key then v else lookupAssocNat rest key

def listMem720B (x : Fin 720) : List (Fin 720) → Bool
  | [] => false
  | a :: rest => Nat.beq x.val a.val || listMem720B x rest

theorem listMem720B_true_iff (x : Fin 720) :
    ∀ L : List (Fin 720), listMem720B x L = true ↔ x ∈ L
  | [] => by simp [listMem720B]
  | a :: rest => by
    simp only [listMem720B, Bool.or_eq_true, Nat.beq_eq, listMem720B_true_iff x rest, List.mem_cons]
    exact ⟨fun h => h.elim (fun he => Or.inl (Fin.ext he)) Or.inr,
           fun h => h.elim (fun he => Or.inl (congrArg Fin.val he)) Or.inr⟩

def listNodup720B : List (Fin 720) → Bool
  | [] => true
  | a :: rest => !(listMem720B a rest) && listNodup720B rest

theorem listNodup720B_true : ∀ L : List (Fin 720), listNodup720B L = true → L.Nodup
  | [], _ => List.nodup_nil
  | a :: rest, h => by
    unfold listNodup720B at h
    have ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp h
    apply List.nodup_cons.mpr
    refine ⟨fun hmem => ?_, listNodup720B_true rest h2⟩
    have hm := (listMem720B_true_iff a rest).mpr hmem
    simp [hm] at h1

def listEq720B : List (Fin 720) → List (Fin 720) → Bool
  | [], [] => true
  | a :: xs, b :: ys => Nat.beq a.val b.val && listEq720B xs ys
  | _, _ => false

theorem listEq720B_sound : ∀ L1 L2 : List (Fin 720), listEq720B L1 L2 = true → L1 = L2
  | [], [], _ => rfl
  | a :: xs, b :: ys, h => by
    unfold listEq720B at h
    have ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp h
    rw [Fin.ext (Nat.beq_eq.mp h1), listEq720B_sound xs ys h2]
  | [], _ :: _, h => by cases h
  | _ :: _, [], h => by cases h

def listCountInt {α : Type} (L : List α) (p : α → Bool) : Int :=
  L.foldl (fun acc x => if p x then acc + 1 else acc) 0

theorem listCountInt_cons {α : Type} (a : α) (L : List α) (p : α → Bool) :
    listCountInt (a :: L) p = (if p a then 1 else 0) + listCountInt L p := by
  have hgen : ∀ (xs : List α) (init : Int),
      xs.foldl (fun acc x => if p x then acc + 1 else acc) init =
      init + xs.foldl (fun acc x => if p x then acc + 1 else acc) 0 := by
    intro xs; induction xs with
    | nil => intro init; simp
    | cons y ys ih =>
      intro init; simp only [List.foldl_cons]
      rw [ih (if p y then init + 1 else init), ih (if p y then 0 + 1 else 0)]
      split <;> omega
  unfold listCountInt; simp only [List.foldl_cons]
  rw [hgen L (if p a then 0 + 1 else 0)]; split <;> omega

theorem listCountInt_map {α β : Type} (L : List α) (f : α → β) (p : β → Bool) :
    listCountInt (L.map f) p = listCountInt L (fun x => p (f x)) := by
  induction L with
  | nil => rfl
  | cons a rest ih => simp only [List.map_cons, listCountInt_cons, ih]

theorem sumInt_filter_eq_listCount {N : Nat} (L : List (Fin N)) (hnd : L.Nodup)
    (inL : Fin N → Bool) (hmem : ∀ y : Fin N, y ∈ L ↔ inL y = true) (q : Fin N → Bool) :
    sumInt (fun y : Fin N => if inL y then (if q y then (1 : Int) else 0) else 0) =
    listCountInt L q := by
  induction L generalizing inL with
  | nil =>
    have h0 : ∀ y : Fin N, (if inL y then (if q y then (1 : Int) else 0) else 0) = 0 := by
      intro y; have hf : inL y = false := Bool.eq_false_iff.mpr (fun ht => nomatch (hmem y).mpr ht); simp [hf]
    rw [sumInt_congr h0, sumInt_zero]; rfl
  | cons a rest ih =>
    have ha_not : a ∉ rest := (List.nodup_cons.mp hnd).1
    have hrest_nd : rest.Nodup := (List.nodup_cons.mp hnd).2
    let inR : Fin N → Bool := fun y => decide (y ∈ rest)
    have hmemR : ∀ y : Fin N, y ∈ rest ↔ inR y = true := fun y => by dsimp only [inR]; exact (decide_eq_true_iff).symm
    have hsplit : ∀ y : Fin N,
        (if inL y then (if q y then (1 : Int) else 0) else 0) =
        (if y = a then (if q a then 1 else 0) else 0) +
        (if inR y then (if q y then (1 : Int) else 0) else 0) := by
      intro y; by_cases hya : y = a
      · subst hya
        have ht : inL y = true := (hmem y).mp (List.mem_cons_self ..)
        have hf : inR y = false := Bool.eq_false_iff.mpr (fun h => ha_not ((hmemR y).mpr h))
        simp [ht, hf]
      · simp only [hya, ↓reduceIte, Int.zero_add]
        by_cases hyr : y ∈ rest
        · simp [(hmem y).mp (List.mem_cons_of_mem a hyr), (hmemR y).mp hyr]
        · have hf1 : inL y = false := Bool.eq_false_iff.mpr (fun ht => by
            cases (hmem y).mpr ht with | head => exact hya rfl | tail _ htl => exact hyr htl)
          have hf2 : inR y = false := Bool.eq_false_iff.mpr (fun ht => hyr ((hmemR y).mpr ht))
          simp [hf1, hf2]
    rw [sumInt_congr hsplit, sumInt_add, sumInt_indicator a, ih hrest_nd inR hmemR, listCountInt_cons]

-- ============================================================================
-- 1. Raw Combinatorial Definition of S_6, Cayley Distance, & Permutation Codes
-- ============================================================================

def c0 : Fin 6 := ⟨0, by omega⟩
def c1 : Fin 6 := ⟨1, by omega⟩
def c2 : Fin 6 := ⟨2, by omega⟩
def c3 : Fin 6 := ⟨3, by omega⟩
def c4 : Fin 6 := ⟨4, by omega⟩
def c5 : Fin 6 := ⟨5, by omega⟩

structure Perm6 where
  p0 : Fin 6
  p1 : Fin 6
  p2 : Fin 6
  p3 : Fin 6
  p4 : Fin 6
  p5 : Fin 6

namespace Perm6

def beq (p q : Perm6) : Bool :=
  Nat.beq p.p0.val q.p0.val && Nat.beq p.p1.val q.p1.val && Nat.beq p.p2.val q.p2.val &&
  Nat.beq p.p3.val q.p3.val && Nat.beq p.p4.val q.p4.val && Nat.beq p.p5.val q.p5.val

theorem beq_iff_eq (p q : Perm6) : p.beq q = true ↔ p = q := by
  cases p; cases q; unfold beq
  simp only [Bool.and_eq_true, Nat.beq_eq]
  constructor
  · rintro ⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩
    have e0 := Fin.ext h0; have e1 := Fin.ext h1; have e2 := Fin.ext h2
    have e3 := Fin.ext h3; have e4 := Fin.ext h4; have e5 := Fin.ext h5
    subst e0; subst e1; subst e2; subst e3; subst e4; subst e5; rfl
  · intro h; cases h; exact ⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩

def apply (p : Perm6) (i : Fin 6) : Fin 6 :=
  match i.val with
  | 0 => p.p0 | 1 => p.p1 | 2 => p.p2 | 3 => p.p3 | 4 => p.p4 | _ => p.p5

theorem ext {p q : Perm6} (h : ∀ i : Fin 6, p.apply i = q.apply i) : p = q := by
  cases p; cases q
  have h0 := h c0; have h1 := h c1; have h2 := h c2
  have h3 := h c3; have h4 := h c4; have h5 := h c5
  simp only [apply, c0, c1, c2, c3, c4, c5] at h0 h1 h2 h3 h4 h5
  subst h0; subst h1; subst h2; subst h3; subst h4; subst h5; rfl

def id : Perm6 := ⟨c0, c1, c2, c3, c4, c5⟩

def mul (p q : Perm6) : Perm6 :=
  ⟨p.apply q.p0, p.apply q.p1, p.apply q.p2, p.apply q.p3, p.apply q.p4, p.apply q.p5⟩

def findPos (p : Perm6) (t : Fin 6) : Fin 6 :=
  let tv := t.val
  if Nat.beq p.p0.val tv then c0 else if Nat.beq p.p1.val tv then c1 else if Nat.beq p.p2.val tv then c2
  else if Nat.beq p.p3.val tv then c3 else if Nat.beq p.p4.val tv then c4 else c5

def inv (p : Perm6) : Perm6 :=
  ⟨p.findPos c0, p.findPos c1, p.findPos c2, p.findPos c3, p.findPos c4, p.findPos c5⟩

def conj (g x : Perm6) : Perm6 := (g.mul x).mul g.inv

def IsPerm (p : Perm6) : Prop :=
  ∀ j : Fin 6, p.apply (p.findPos j) = j ∧ p.findPos (p.apply j) = j

def isPermB (p : Perm6) : Bool :=
  Nat.beq (p.apply (p.findPos c0)).val 0 && Nat.beq (p.findPos (p.apply c0)).val 0 &&
  Nat.beq (p.apply (p.findPos c1)).val 1 && Nat.beq (p.findPos (p.apply c1)).val 1 &&
  Nat.beq (p.apply (p.findPos c2)).val 2 && Nat.beq (p.findPos (p.apply c2)).val 2 &&
  Nat.beq (p.apply (p.findPos c3)).val 3 && Nat.beq (p.findPos (p.apply c3)).val 3 &&
  Nat.beq (p.apply (p.findPos c4)).val 4 && Nat.beq (p.findPos (p.apply c4)).val 4 &&
  Nat.beq (p.apply (p.findPos c5)).val 5 && Nat.beq (p.findPos (p.apply c5)).val 5

theorem isPermB_sound (p : Perm6) (h : p.isPermB = true) : p.IsPerm := by
  unfold isPermB at h
  simp only [Bool.and_eq_true, Nat.beq_eq] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨a0, b0⟩, a1⟩, b1⟩, a2⟩, b2⟩, a3⟩, b3⟩, a4⟩, b4⟩, a5⟩, b5⟩
  intro j; rcases j with ⟨jv, hjv⟩
  match jv, hjv with
  | 0, _ => exact ⟨Fin.ext a0, Fin.ext b0⟩ | 1, _ => exact ⟨Fin.ext a1, Fin.ext b1⟩
  | 2, _ => exact ⟨Fin.ext a2, Fin.ext b2⟩ | 3, _ => exact ⟨Fin.ext a3, Fin.ext b3⟩
  | 4, _ => exact ⟨Fin.ext a4, Fin.ext b4⟩ | 5, _ => exact ⟨Fin.ext a5, Fin.ext b5⟩

theorem id_apply (i : Fin 6) : id.apply i = i := by
  rcases i with ⟨v, hv⟩; match v, hv with | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ => rfl

theorem mul_apply (p q : Perm6) (i : Fin 6) : (p.mul q).apply i = p.apply (q.apply i) := by
  rcases i with ⟨v, hv⟩; match v, hv with | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ => rfl

theorem inv_apply (p : Perm6) (i : Fin 6) : p.inv.apply i = p.findPos i := by
  rcases i with ⟨v, hv⟩; match v, hv with | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ => rfl

theorem mul_assoc (p q r : Perm6) : (p.mul q).mul r = p.mul (q.mul r) := by
  apply ext; intro i; rw [mul_apply, mul_apply, mul_apply, mul_apply]

theorem mul_id_left (p : Perm6) : id.mul p = p := by
  apply ext; intro i; rw [mul_apply, id_apply]

theorem mul_id_right (p : Perm6) : p.mul id = p := by
  apply ext; intro i; rw [mul_apply, id_apply]

theorem mul_inv_right (p : Perm6) (hp : p.IsPerm) : p.mul p.inv = id := by
  apply ext; intro i; rw [mul_apply, inv_apply, id_apply]; exact (hp i).1

theorem mul_inv_left (p : Perm6) (hp : p.IsPerm) : p.inv.mul p = id := by
  apply ext; intro i; rw [mul_apply, inv_apply, id_apply]; exact (hp i).2

theorem findPos_eq_of_inj (r : Perm6) (hinj : ∀ x y : Fin 6, r.apply x = r.apply y → x = y)
    (i j : Fin 6) (h : r.apply i = j) : r.findPos j = i := by
  unfold findPos; dsimp only
  have h0 : Nat.beq r.p0.val j.val = true ↔ i = c0 := by
    rw [Nat.beq_eq]; exact ⟨fun he => (hinj c0 i ((Fin.ext he).trans h.symm)).symm, fun he => by subst he; exact congrArg Fin.val h⟩
  have h1 : Nat.beq r.p1.val j.val = true ↔ i = c1 := by
    rw [Nat.beq_eq]; exact ⟨fun he => (hinj c1 i ((Fin.ext he).trans h.symm)).symm, fun he => by subst he; exact congrArg Fin.val h⟩
  have h2 : Nat.beq r.p2.val j.val = true ↔ i = c2 := by
    rw [Nat.beq_eq]; exact ⟨fun he => (hinj c2 i ((Fin.ext he).trans h.symm)).symm, fun he => by subst he; exact congrArg Fin.val h⟩
  have h3 : Nat.beq r.p3.val j.val = true ↔ i = c3 := by
    rw [Nat.beq_eq]; exact ⟨fun he => (hinj c3 i ((Fin.ext he).trans h.symm)).symm, fun he => by subst he; exact congrArg Fin.val h⟩
  have h4 : Nat.beq r.p4.val j.val = true ↔ i = c4 := by
    rw [Nat.beq_eq]; exact ⟨fun he => (hinj c4 i ((Fin.ext he).trans h.symm)).symm, fun he => by subst he; exact congrArg Fin.val h⟩
  rcases i with ⟨iv, hiv⟩
  match iv, hiv with
  | 0, _ => simp [h0.mpr rfl]; rfl
  | 1, _ => have hb0 := Bool.eq_false_iff.mpr (fun ht => by cases h0.mp ht); simp [hb0, h1.mpr rfl]; rfl
  | 2, _ =>
    have hb0 := Bool.eq_false_iff.mpr (fun ht => by cases h0.mp ht)
    have hb1 := Bool.eq_false_iff.mpr (fun ht => by cases h1.mp ht); simp [hb0, hb1, h2.mpr rfl]; rfl
  | 3, _ =>
    have hb0 := Bool.eq_false_iff.mpr (fun ht => by cases h0.mp ht)
    have hb1 := Bool.eq_false_iff.mpr (fun ht => by cases h1.mp ht)
    have hb2 := Bool.eq_false_iff.mpr (fun ht => by cases h2.mp ht); simp [hb0, hb1, hb2, h3.mpr rfl]; rfl
  | 4, _ =>
    have hb0 := Bool.eq_false_iff.mpr (fun ht => by cases h0.mp ht)
    have hb1 := Bool.eq_false_iff.mpr (fun ht => by cases h1.mp ht)
    have hb2 := Bool.eq_false_iff.mpr (fun ht => by cases h2.mp ht)
    have hb3 := Bool.eq_false_iff.mpr (fun ht => by cases h3.mp ht); simp [hb0, hb1, hb2, hb3, h4.mpr rfl]; rfl
  | 5, _ =>
    have hb0 := Bool.eq_false_iff.mpr (fun ht => by cases h0.mp ht)
    have hb1 := Bool.eq_false_iff.mpr (fun ht => by cases h1.mp ht)
    have hb2 := Bool.eq_false_iff.mpr (fun ht => by cases h2.mp ht)
    have hb3 := Bool.eq_false_iff.mpr (fun ht => by cases h3.mp ht)
    have hb4 := Bool.eq_false_iff.mpr (fun ht => by cases h4.mp ht); simp [hb0, hb1, hb2, hb3, hb4]; rfl

theorem isPerm_inj (p : Perm6) (hp : p.IsPerm) (x y : Fin 6) (h : p.apply x = p.apply y) : x = y := by
  have := congrArg p.findPos h; rw [(hp x).2, (hp y).2] at this; exact this

theorem mul_isPerm (p q : Perm6) (hp : p.IsPerm) (hq : q.IsPerm) : (p.mul q).IsPerm := by
  have hinj : ∀ x y : Fin 6, (p.mul q).apply x = (p.mul q).apply y → x = y := by
    intro x y h; rw [mul_apply, mul_apply] at h; exact isPerm_inj q hq x y (isPerm_inj p hp _ _ h)
  intro j
  have hfp : (p.mul q).findPos j = q.findPos (p.findPos j) := by
    apply findPos_eq_of_inj (p.mul q) hinj; rw [mul_apply, (hq (p.findPos j)).1, (hp j).1]
  exact ⟨by rw [hfp, mul_apply, (hq (p.findPos j)).1, (hp j).1],
         by rw [mul_apply]; exact findPos_eq_of_inj (p.mul q) hinj j _ (by rw [mul_apply])⟩

theorem inv_isPerm (p : Perm6) (hp : p.IsPerm) : p.inv.IsPerm := by
  have hinj : ∀ x y : Fin 6, p.inv.apply x = p.inv.apply y → x = y := by
    intro x y h; rw [inv_apply, inv_apply] at h; have := congrArg p.apply h; rw [(hp x).1, (hp y).1] at this; exact this
  intro j
  have hfp : p.inv.findPos j = p.apply j := by
    apply findPos_eq_of_inj p.inv hinj; rw [inv_apply]; exact (hp j).2
  exact ⟨by rw [hfp, inv_apply]; exact (hp j).2, findPos_eq_of_inj p.inv hinj j _ rfl⟩

end Perm6

def pickRem : List (Fin 6) → Nat → Fin 6 × List (Fin 6)
  | [], _ => (c0, [])
  | x :: xs, 0 => (x, xs)
  | x :: xs, k + 1 => let r := pickRem xs k; (r.1, x :: r.2)

def findRem (a : Fin 6) : List (Fin 6) → Nat × List (Fin 6)
  | [] => (0, [])
  | x :: xs => if Nat.beq x.val a.val then (0, xs) else let r := findRem a xs; (r.1 + 1, x :: r.2)

theorem findRem_spec (a : Fin 6) : ∀ (L : List (Fin 6)), a ∈ L →
    (findRem a L).1 < L.length ∧ (findRem a L).2.length + 1 = L.length ∧
    pickRem L (findRem a L).1 = (a, (findRem a L).2) ∧
    (∀ b : Fin 6, b ∈ L → b ≠ a → b ∈ (findRem a L).2)
  | [], h => nomatch h
  | x :: xs, h => by
    unfold findRem
    by_cases hxa : x = a
    · subst hxa; simp only [Nat.beq_refl, ↓reduceIte, List.length_cons]
      refine ⟨Nat.zero_lt_succ _, trivial, rfl, fun b hb hba => ?_⟩
      cases hb with | head => exact False.elim (hba rfl) | tail _ htl => exact htl
    · have hne : Nat.beq x.val a.val = false := Bool.eq_false_iff.mpr (fun ht => hxa (Fin.ext (Nat.beq_eq.mp ht)))
      simp only [hne, Bool.false_eq_true, ↓reduceIte, List.length_cons]
      have ha_xs : a ∈ xs := by cases h with | head => exact False.elim (hxa rfl) | tail _ htl => exact htl
      have ih := findRem_spec a xs ha_xs
      refine ⟨Nat.succ_lt_succ ih.1, congrArg Nat.succ ih.2.1, ?_, fun b hb hba => ?_⟩
      · simp only [pickRem, ih.2.2.1]
      · cases hb with | head => exact List.mem_cons_self .. | tail _ htl => exact List.mem_cons_of_mem x (ih.2.2.2 b htl hba)

def fin6All : List (Fin 6) := [c0, c1, c2, c3, c4, c5]

theorem mem_fin6All (a : Fin 6) : a ∈ fin6All := by
  rcases a with ⟨v, hv⟩
  match v, hv with
  | 0, _ => exact List.mem_cons_self ..
  | 1, _ => exact List.mem_cons_of_mem _ (List.mem_cons_self ..)
  | 2, _ => exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
  | 3, _ => exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
  | 4, _ => exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))))
  | 5, _ => exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))))

def ofFin6 (x : Fin 720) : Perm6 :=
  let d0 := x.val / 120; let r0 := x.val % 120
  let d1 := r0 / 24; let r1 := r0 % 24
  let d2 := r1 / 6; let r2 := r1 % 6
  let d3 := r2 / 2; let d4 := r2 % 2
  let s0 := pickRem fin6All d0; let s1 := pickRem s0.2 d1
  let s2 := pickRem s1.2 d2; let s3 := pickRem s2.2 d3
  let s4 := pickRem s3.2 d4; let s5 := pickRem s4.2 0
  ⟨s0.1, s1.1, s2.1, s3.1, s4.1, s5.1⟩

def toFin6Raw (p : Perm6) : Nat :=
  let s0 := findRem p.p0 fin6All; let s1 := findRem p.p1 s0.2
  let s2 := findRem p.p2 s1.2; let s3 := findRem p.p3 s2.2
  let s4 := findRem p.p4 s3.2
  s0.1 * 120 + s1.1 * 24 + s2.1 * 6 + s3.1 * 2 + s4.1

def toFin6 (p : Perm6) : Fin 720 :=
  let v := toFin6Raw p; if h : v < 720 then ⟨v, h⟩ else ⟨0, by omega⟩

def toFin6FastRaw (p : Perm6) : Nat :=
  let a := p.p0.val; let b := p.p1.val; let c := p.p2.val; let d := p.p3.val; let e := p.p4.val
  let d1 := b - (if Nat.blt a b then 1 else 0)
  let d2 := c - (if Nat.blt a c then 1 else 0) - (if Nat.blt b c then 1 else 0)
  let d3 := d - (if Nat.blt a d then 1 else 0) - (if Nat.blt b d then 1 else 0) - (if Nat.blt c d then 1 else 0)
  let d4 := e - (if Nat.blt a e then 1 else 0) - (if Nat.blt b e then 1 else 0) - (if Nat.blt c e then 1 else 0) - (if Nat.blt d e then 1 else 0)
  a * 120 + d1 * 24 + d2 * 6 + d3 * 2 + d4

def toFin6Fast (p : Perm6) : Fin 720 :=
  let v := toFin6FastRaw p; if h : v < 720 then ⟨v, h⟩ else ⟨0, by omega⟩

theorem ofFin6_toFin6 (p : Perm6) (hp : p.IsPerm) : ofFin6 (toFin6 p) = p := by
  have hne : ∀ (i j : Fin 6), i ≠ j → p.apply i ≠ p.apply j :=
    fun i j hij he => hij (Perm6.isPerm_inj p hp i j he)
  have h01 : p.p1 ≠ p.p0 := hne c1 c0 (by decide)
  have h02 : p.p2 ≠ p.p0 := hne c2 c0 (by decide)
  have h12 : p.p2 ≠ p.p1 := hne c2 c1 (by decide)
  have h03 : p.p3 ≠ p.p0 := hne c3 c0 (by decide)
  have h13 : p.p3 ≠ p.p1 := hne c3 c1 (by decide)
  have h23 : p.p3 ≠ p.p2 := hne c3 c2 (by decide)
  have h04 : p.p4 ≠ p.p0 := hne c4 c0 (by decide)
  have h14 : p.p4 ≠ p.p1 := hne c4 c1 (by decide)
  have h24 : p.p4 ≠ p.p2 := hne c4 c2 (by decide)
  have h34 : p.p4 ≠ p.p3 := hne c4 c3 (by decide)
  have h05 : p.p5 ≠ p.p0 := hne c5 c0 (by decide)
  have h15 : p.p5 ≠ p.p1 := hne c5 c1 (by decide)
  have h25 : p.p5 ≠ p.p2 := hne c5 c2 (by decide)
  have h35 : p.p5 ≠ p.p3 := hne c5 c3 (by decide)
  have h45 : p.p5 ≠ p.p4 := hne c5 c4 (by decide)
  have hs0 := findRem_spec p.p0 fin6All (mem_fin6All p.p0)
  have hs1 := findRem_spec p.p1 (findRem p.p0 fin6All).2 (hs0.2.2.2 p.p1 (mem_fin6All p.p1) h01)
  have hs2 := findRem_spec p.p2 (findRem p.p1 (findRem p.p0 fin6All).2).2
    (hs1.2.2.2 p.p2 (hs0.2.2.2 p.p2 (mem_fin6All p.p2) h02) h12)
  have hs3 := findRem_spec p.p3 (findRem p.p2 (findRem p.p1 (findRem p.p0 fin6All).2).2).2
    (hs2.2.2.2 p.p3 (hs1.2.2.2 p.p3 (hs0.2.2.2 p.p3 (mem_fin6All p.p3) h03) h13) h23)
  have hs4 := findRem_spec p.p4 (findRem p.p3 (findRem p.p2 (findRem p.p1 (findRem p.p0 fin6All).2).2).2).2
    (hs3.2.2.2 p.p4 (hs2.2.2.2 p.p4 (hs1.2.2.2 p.p4 (hs0.2.2.2 p.p4 (mem_fin6All p.p4) h04) h14) h24) h34)
  have hs5 := findRem_spec p.p5 (findRem p.p4 (findRem p.p3 (findRem p.p2 (findRem p.p1 (findRem p.p0 fin6All).2).2).2).2).2
    (hs4.2.2.2 p.p5 (hs3.2.2.2 p.p5 (hs2.2.2.2 p.p5 (hs1.2.2.2 p.p5 (hs0.2.2.2 p.p5 (mem_fin6All p.p5) h05) h15) h25) h35) h45)
  have hl0 : fin6All.length = 6 := rfl
  have hd0 : (findRem p.p0 fin6All).1 < 6 := by have := hs0.1; omega
  have hl1 : (findRem p.p0 fin6All).2.length = 5 := by have := hs0.2.1; omega
  have hd1 : (findRem p.p1 (findRem p.p0 fin6All).2).1 < 5 := by have := hs1.1; omega
  have hl2 : (findRem p.p1 (findRem p.p0 fin6All).2).2.length = 4 := by have := hs1.2.1; omega
  have hd2 : (findRem p.p2 (findRem p.p1 (findRem p.p0 fin6All).2).2).1 < 4 := by have := hs2.1; omega
  have hl3 : (findRem p.p2 (findRem p.p1 (findRem p.p0 fin6All).2).2).2.length = 3 := by have := hs2.2.1; omega
  have hd3 : (findRem p.p3 (findRem p.p2 (findRem p.p1 (findRem p.p0 fin6All).2).2).2).1 < 3 := by have := hs3.1; omega
  have hl4 : (findRem p.p3 (findRem p.p2 (findRem p.p1 (findRem p.p0 fin6All).2).2).2).2.length = 2 := by have := hs3.2.1; omega
  have hd4 : (findRem p.p4 (findRem p.p3 (findRem p.p2 (findRem p.p1 (findRem p.p0 fin6All).2).2).2).2).1 < 2 := by have := hs4.1; omega
  have hl5 : (findRem p.p4 (findRem p.p3 (findRem p.p2 (findRem p.p1 (findRem p.p0 fin6All).2).2).2).2).2.length = 1 := by have := hs4.2.1; omega
  have hd5 : (findRem p.p5 (findRem p.p4 (findRem p.p3 (findRem p.p2 (findRem p.p1 (findRem p.p0 fin6All).2).2).2).2).2).1 = 0 := by have := hs5.1; omega
  have hlt720 : toFin6Raw p < 720 := by unfold toFin6Raw; dsimp only; omega
  have hval : (toFin6 p).val =
      (findRem p.p0 fin6All).1 * 120 +
      (findRem p.p1 (findRem p.p0 fin6All).2).1 * 24 +
      (findRem p.p2 (findRem p.p1 (findRem p.p0 fin6All).2).2).1 * 6 +
      (findRem p.p3 (findRem p.p2 (findRem p.p1 (findRem p.p0 fin6All).2).2).2).1 * 2 +
      (findRem p.p4 (findRem p.p3 (findRem p.p2 (findRem p.p1 (findRem p.p0 fin6All).2).2).2).2).1 := by
    unfold toFin6; simp only [hlt720, ↓reduceDIte]; rfl
  have hq0 : (toFin6 p).val / 120 = (findRem p.p0 fin6All).1 := by rw [hval]; omega
  have hr0 : (toFin6 p).val % 120 =
      (findRem p.p1 (findRem p.p0 fin6All).2).1 * 24 +
      (findRem p.p2 (findRem p.p1 (findRem p.p0 fin6All).2).2).1 * 6 +
      (findRem p.p3 (findRem p.p2 (findRem p.p1 (findRem p.p0 fin6All).2).2).2).1 * 2 +
      (findRem p.p4 (findRem p.p3 (findRem p.p2 (findRem p.p1 (findRem p.p0 fin6All).2).2).2).2).1 := by rw [hval]; omega
  have hq1 : ((toFin6 p).val % 120) / 24 = (findRem p.p1 (findRem p.p0 fin6All).2).1 := by rw [hr0]; omega
  have hr1 : ((toFin6 p).val % 120) % 24 =
      (findRem p.p2 (findRem p.p1 (findRem p.p0 fin6All).2).2).1 * 6 +
      (findRem p.p3 (findRem p.p2 (findRem p.p1 (findRem p.p0 fin6All).2).2).2).1 * 2 +
      (findRem p.p4 (findRem p.p3 (findRem p.p2 (findRem p.p1 (findRem p.p0 fin6All).2).2).2).2).1 := by rw [hr0]; omega
  have hq2 : (((toFin6 p).val % 120) % 24) / 6 = (findRem p.p2 (findRem p.p1 (findRem p.p0 fin6All).2).2).1 := by rw [hr1]; omega
  have hr2 : (((toFin6 p).val % 120) % 24) % 6 =
      (findRem p.p3 (findRem p.p2 (findRem p.p1 (findRem p.p0 fin6All).2).2).2).1 * 2 +
      (findRem p.p4 (findRem p.p3 (findRem p.p2 (findRem p.p1 (findRem p.p0 fin6All).2).2).2).2).1 := by rw [hr1]; omega
  have hq3 : ((((toFin6 p).val % 120) % 24) % 6) / 2 = (findRem p.p3 (findRem p.p2 (findRem p.p1 (findRem p.p0 fin6All).2).2).2).1 := by rw [hr2]; omega
  have hq4 : ((((toFin6 p).val % 120) % 24) % 6) % 2 = (findRem p.p4 (findRem p.p3 (findRem p.p2 (findRem p.p1 (findRem p.p0 fin6All).2).2).2).2).1 := by rw [hr2]; omega
  have hp5 : (pickRem (findRem p.p4 (findRem p.p3 (findRem p.p2 (findRem p.p1 (findRem p.p0 fin6All).2).2).2).2).2 0).1 = p.p5 := by
    have := hs5.2.2.1; rw [hd5] at this; exact congrArg Prod.fst this
  unfold ofFin6; dsimp only
  rw [hq0, hq1, hq2, hq3, hq4, hs0.2.2.1, hs1.2.2.1, hs2.2.2.1, hs3.2.2.1, hs4.2.2.1, hp5]

def isCycleMin6 (p : Perm6) (i : Fin 6) : Bool :=
  let i1 := p.apply i; let i2 := p.apply i1; let i3 := p.apply i2
  let i4 := p.apply i3; let i5 := p.apply i4
  Nat.ble i.val i1.val && Nat.ble i.val i2.val && Nat.ble i.val i3.val && Nat.ble i.val i4.val && Nat.ble i.val i5.val

def numCycles6 (p : Perm6) : Nat :=
  (if isCycleMin6 p c0 then 1 else 0) + (if isCycleMin6 p c1 then 1 else 0) +
  (if isCycleMin6 p c2 then 1 else 0) + (if isCycleMin6 p c3 then 1 else 0) +
  (if isCycleMin6 p c4 then 1 else 0) + (if isCycleMin6 p c5 then 1 else 0)

def cayleyDist6 (p : Perm6) : Nat := 6 - numCycles6 p

/-- RAW COMBINATORIAL DEFINITION of a Cayley permutation code in `S_6` of minimum distance `d`:
    for all distinct codewords `u, v ∈ C`, the Cayley (transposition) distance
    `d_C(u, v) = 6 - numCycles(u⁻¹ v)` is at least `d`. -/
def IsCayleyPerm6Code (C : List (Fin 720)) (d : Nat) : Prop :=
  ∀ u ∈ C, ∀ v ∈ C, u ≠ v → d ≤ cayleyDist6 ((ofFin6 u).inv.mul (ofFin6 v))

-- ============================================================================
-- 2. Symbolic `FinGroup 720` Instance for `S_6` (100% Pure-Bool Checks!)
-- ============================================================================

def fin720 (n : Nat) : Fin 720 :=
  ⟨n % 720, Nat.mod_lt n (by decide)⟩

def toFin6OfFin6Pred (x : Fin 720) : Bool :=
  let p := ofFin6 x
  (toFin6Raw p == x.val) && (toFin6FastRaw p == x.val) && p.isPermB

set_option maxRecDepth 4000 in set_option maxHeartbeats 15000000 in theorem toFin6_ofFin6_s0 : allFinSlice 720 toFin6OfFin6Pred 0 180 (by omega) = true := by decide
set_option maxRecDepth 4000 in set_option maxHeartbeats 15000000 in theorem toFin6_ofFin6_s1 : allFinSlice 720 toFin6OfFin6Pred 180 180 (by omega) = true := by decide
set_option maxRecDepth 4000 in set_option maxHeartbeats 15000000 in theorem toFin6_ofFin6_s2 : allFinSlice 720 toFin6OfFin6Pred 360 180 (by omega) = true := by decide
set_option maxRecDepth 4000 in set_option maxHeartbeats 15000000 in theorem toFin6_ofFin6_s3 : allFinSlice 720 toFin6OfFin6Pred 540 180 (by omega) = true := by decide

theorem toFin6_ofFin6_check :
    allFinFast 720 (fun x =>
      let p := ofFin6 x
      (toFin6Raw p == x.val) && (toFin6FastRaw p == x.val) && p.isPermB) 720 (Nat.le_refl 720) = true :=
  allFinFast_720_of_slices4 toFin6_ofFin6_s0 toFin6_ofFin6_s1 toFin6_ofFin6_s2 toFin6_ofFin6_s3

theorem toFin6_ofFin6 (x : Fin 720) : toFin6 (ofFin6 x) = x := by
  have h := Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (allFinFast_true toFin6_ofFin6_check x)).1
  have hr : toFin6Raw (ofFin6 x) = x.val := beq_iff_eq.mp h.1
  unfold toFin6; have hlt : toFin6Raw (ofFin6 x) < 720 := by omega
  simp only [hlt, ↓reduceDIte]; exact Fin.ext hr

theorem toFin6Fast_ofFin6 (x : Fin 720) : toFin6Fast (ofFin6 x) = x := by
  have h := Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (allFinFast_true toFin6_ofFin6_check x)).1
  have hr : toFin6FastRaw (ofFin6 x) = x.val := beq_iff_eq.mp h.2
  unfold toFin6Fast; have hlt : toFin6FastRaw (ofFin6 x) < 720 := by omega
  simp only [hlt, ↓reduceDIte]; exact Fin.ext hr

theorem ofFin6_isPerm (x : Fin 720) : (ofFin6 x).IsPerm :=
  Perm6.isPermB_sound _ (Bool.and_eq_true_iff.mp (allFinFast_true toFin6_ofFin6_check x)).2

theorem toFin6Fast_eq_toFin6 (p : Perm6) (hp : p.IsPerm) : toFin6Fast p = toFin6 p := by
  have hx := ofFin6_toFin6 p hp
  have h1 := toFin6Fast_ofFin6 (toFin6 p)
  rw [hx] at h1; exact h1

def s6Mul (a b : Fin 720) : Fin 720 := toFin6Fast ((ofFin6 a).mul (ofFin6 b))
def s6Inv (a : Fin 720) : Fin 720 := toFin6Fast (ofFin6 a).inv

theorem ofFin6_s6Mul (a b : Fin 720) : ofFin6 (s6Mul a b) = (ofFin6 a).mul (ofFin6 b) := by
  unfold s6Mul; rw [
    toFin6Fast_eq_toFin6 _ (Perm6.mul_isPerm _ _ (ofFin6_isPerm a) (ofFin6_isPerm b)),
    ofFin6_toFin6 _ (Perm6.mul_isPerm _ _ (ofFin6_isPerm a) (ofFin6_isPerm b))]

theorem ofFin6_s6Inv (a : Fin 720) : ofFin6 (s6Inv a) = (ofFin6 a).inv := by
  unfold s6Inv; rw [
    toFin6Fast_eq_toFin6 _ (Perm6.inv_isPerm _ (ofFin6_isPerm a)),
    ofFin6_toFin6 _ (Perm6.inv_isPerm _ (ofFin6_isPerm a))]

theorem ofFin6_zero : ofFin6 ⟨0, by omega⟩ = Perm6.id := rfl

def s6Group : FinGroup 720 where
  e := ⟨0, by omega⟩; mul := s6Mul; inv := s6Inv
  mul_assoc := fun a b c => by
    have h1 : ofFin6 (s6Mul (s6Mul a b) c) = ofFin6 (s6Mul a (s6Mul b c)) := by
      rw [ofFin6_s6Mul, ofFin6_s6Mul, ofFin6_s6Mul, ofFin6_s6Mul, Perm6.mul_assoc]
    have := congrArg toFin6 h1; rw [toFin6_ofFin6, toFin6_ofFin6] at this; exact this
  mul_e_left := fun a => by
    have h1 : ofFin6 (s6Mul ⟨0, by omega⟩ a) = ofFin6 a := by rw [ofFin6_s6Mul, ofFin6_zero, Perm6.mul_id_left]
    have := congrArg toFin6 h1; rw [toFin6_ofFin6, toFin6_ofFin6] at this; exact this
  mul_e_right := fun a => by
    have h1 : ofFin6 (s6Mul a ⟨0, by omega⟩) = ofFin6 a := by rw [ofFin6_s6Mul, ofFin6_zero, Perm6.mul_id_right]
    have := congrArg toFin6 h1; rw [toFin6_ofFin6, toFin6_ofFin6] at this; exact this
  mul_inv_left := fun a => by
    have h1 : ofFin6 (s6Mul (s6Inv a) a) = ofFin6 ⟨0, by omega⟩ := by
      rw [ofFin6_s6Mul, ofFin6_s6Inv, Perm6.mul_inv_left _ (ofFin6_isPerm a), ofFin6_zero]
    have := congrArg toFin6 h1; rw [toFin6_ofFin6, toFin6_ofFin6] at this; exact this
  mul_inv_right := fun a => by
    have h1 : ofFin6 (s6Mul a (s6Inv a)) = ofFin6 ⟨0, by omega⟩ := by
      rw [ofFin6_s6Mul, ofFin6_s6Inv, Perm6.mul_inv_right _ (ofFin6_isPerm a), ofFin6_zero]
    have := congrArg toFin6 h1; rw [toFin6_ofFin6, toFin6_ofFin6] at this; exact this

theorem ofFin6_s6Group_mul (a b : Fin 720) : ofFin6 (s6Group.mul a b) = (ofFin6 a).mul (ofFin6 b) := ofFin6_s6Mul a b
theorem ofFin6_s6Group_inv (a : Fin 720) : ofFin6 (s6Group.inv a) = (ofFin6 a).inv := ofFin6_s6Inv a

theorem ofFin6_s6Conj (g x : Fin 720) : ofFin6 (s6Group.conj g x) = (ofFin6 g).conj (ofFin6 x) := by
  unfold FinGroup.conj Perm6.conj
  rw [ofFin6_s6Group_mul, ofFin6_s6Group_mul, ofFin6_s6Group_inv]

theorem s6Conj_eq_fast (g x : Fin 720) : s6Group.conj g x = toFin6Fast ((ofFin6 g).conj (ofFin6 x)) := by
  rw [← ofFin6_s6Conj g x, toFin6Fast_ofFin6]

theorem s6Conj_val_eq_fastRaw (g x : Fin 720) : (s6Group.conj g x).val = toFin6FastRaw ((ofFin6 g).conj (ofFin6 x)) := by
  rw [← ofFin6_s6Conj g x]
  have h := Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (allFinFast_true toFin6_ofFin6_check (s6Group.conj g x))).1
  exact (beq_iff_eq.mp h.2).symm

theorem s6Inv_val_eq_fastRaw (x : Fin 720) : (s6Group.inv x).val = toFin6FastRaw (ofFin6 x).inv := by
  have h := Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (allFinFast_true toFin6_ofFin6_check (s6Inv x))).1
  have hr := beq_iff_eq.mp h.2
  rw [ofFin6_s6Inv] at hr; exact hr.symm

theorem s6Mul_inv_val_eq_fastRaw (a b : Fin 720) :
    (s6Group.mul (s6Group.inv a) b).val = toFin6FastRaw ((ofFin6 a).inv.mul (ofFin6 b)) := by
  have h := Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (allFinFast_true toFin6_ofFin6_check (s6Mul (s6Inv a) b))).1
  have hr := beq_iff_eq.mp h.2
  rw [ofFin6_s6Mul, ofFin6_s6Inv] at hr; exact hr.symm

theorem ofFin6_inj (a b : Fin 720) (h : ofFin6 a = ofFin6 b) : a = b := by
  have := congrArg toFin6 h; rw [toFin6_ofFin6, toFin6_ofFin6] at this; exact this

-- ============================================================================
-- 3. `S_6` 3-Point Conjugation- & `S_3`-Invariant Orbit Scheme (`G_orb = 42`)
-- ============================================================================

def optFin42 (n : Nat) : Option (Fin 42) := if h : n < 42 then some ⟨n, h⟩ else none
def s6Allowed (z : Fin 720) : Bool := (z.val == 0) || Nat.ble 4 (cayleyDist6 (ofFin6 z))

def classOrbRawTree : QTreeNat := (.n4 176 360 536 (.n4 40 88 128 (.n4 8 16 24 (.l8 0 42 42 42 42 42 42 42) (.l8 42 42 42 42 42 42 42 42) (.l8 42 42 42 42 42 42 42 42) (.n2 32 (.l8 42 42 42 42 42 42 42 42) (.l8 42 1 1 42 42 1 42 42))) (.n4 48 64 72 (.l8 42 1 1 42 42 42 1 42) (.n2 56 (.l8 42 42 42 1 1 42 42 42) (.l8 42 42 42 42 42 42 42 1)) (.l8 1 42 42 42 1 42 42 1) (.n2 80 (.l8 42 1 42 42 42 1 42 42) (.l8 42 42 42 42 42 1 42 42))) (.n4 96 104 112 (.l8 42 1 1 42 42 1 42 42) (.l8 1 42 42 42 1 42 42 42) (.l8 42 42 42 42 1 42 42 42) (.n2 120 (.l8 1 42 42 1 1 42 42 42) (.l8 42 42 42 42 42 42 42 42))) (.n4 136 152 160 (.l8 42 2 2 42 42 2 42 42) (.n2 144 (.l8 42 2 2 42 42 42 2 42) (.l8 42 42 42 3 3 42 42 2)) (.l8 1 4 4 1 1 4 42 1) (.n2 168 (.l8 2 4 4 1 1 42 4 2) (.l8 42 2 1 4 4 1 42 42)))) (.n4 216 264 312 (.n4 184 192 200 (.l8 42 1 1 42 42 3 1 4) (.l8 4 2 3 42 4 1 2 4) (.l8 1 4 42 1 2 4 42 1) (.n2 208 (.l8 42 42 42 1 1 4 42 2) (.l8 3 4 4 2 3 4 42 1))) (.n4 224 240 248 (.l8 4 1 1 42 4 2 1 42) (.n2 232 (.l8 42 42 1 42 4 1 2 42) (.l8 4 3 2 4 4 3 1 42)) (.l8 42 42 42 3 3 42 42 2) (.n2 256 (.l8 1 4 4 1 1 4 42 1) (.l8 2 4 4 1 1 42 4 2))) (.n4 272 288 296 (.l8 42 42 42 42 42 42 42 42) (.n2 280 (.l8 42 1 1 42 42 1 42 42) (.l8 42 1 1 42 42 42 1 42)) (.l8 42 42 42 2 2 42 42 2) (.n2 304 (.l8 1 4 4 1 1 4 42 2) (.l8 3 4 4 1 2 42 4 3))) (.n4 320 336 344 (.l8 42 2 42 42 42 2 1 4) (.n2 328 (.l8 42 1 2 4 42 3 1 4) (.l8 4 2 2 4 4 3 1 42)) (.l8 2 42 42 42 2 42 4 1) (.n2 352 (.l8 1 42 4 2 3 42 4 1) (.l8 2 4 4 2 3 4 42 1)))) (.n4 400 448 488 (.n4 368 376 384 (.l8 42 2 1 4 4 1 42 42) (.l8 42 1 1 42 42 3 1 4) (.l8 4 2 3 42 4 1 2 4) (.n2 392 (.l8 42 42 42 1 1 42 42 42) (.l8 42 42 42 42 42 42 42 1))) (.n4 408 424 432 (.l8 1 42 42 42 1 42 42 1) (.n2 416 (.l8 42 2 1 4 4 1 42 42) (.l8 42 2 2 42 42 2 1 4)) (.l8 4 3 2 42 4 1 3 4) (.n2 440 (.l8 1 4 42 3 2 4 42 2) (.l8 1 4 4 3 42 42 42 1))) (.n4 456 464 472 (.l8 1 42 42 2 2 4 4 2) (.l8 4 1 3 42 4 2 2 42) (.l8 4 1 3 4 42 42 1 42) (.n2 480 (.l8 42 1 2 42 4 2 2 4) (.l8 1 4 42 1 2 4 42 1))) (.n4 496 512 520 (.l8 42 42 42 1 1 4 42 2) (.n2 504 (.l8 3 4 4 2 3 4 42 1) (.l8 42 1 42 42 42 1 42 42)) (.l8 42 42 42 42 42 1 42 42) (.n2 528 (.l8 42 1 1 42 42 1 42 42) (.l8 1 4 42 1 2 4 42 2)))) (.n4 576 624 672 (.n4 544 552 560 (.l8 42 42 42 2 1 4 42 3) (.l8 2 4 4 3 2 4 42 1) (.l8 42 2 1 4 4 3 1 4) (.n2 568 (.l8 42 3 2 4 42 1 42 42) (.l8 42 1 2 4 42 2 2 4))) (.n4 584 600 608 (.l8 3 4 4 2 1 42 4 3) (.n2 592 (.l8 2 4 42 1 1 42 42 1) (.l8 42 42 4 2 2 4 42 2)) (.l8 4 1 1 42 4 2 1 42) (.n2 616 (.l8 42 42 1 42 4 1 2 42) (.l8 4 3 2 4 4 3 1 42))) (.n4 632 648 656 (.l8 1 42 42 42 1 42 42 42) (.n2 640 (.l8 42 42 42 42 1 42 42 42) (.l8 1 42 42 1 1 42 42 42)) (.l8 4 1 1 42 4 2 2 42) (.n2 664 (.l8 42 42 2 42 4 1 3 42) (.l8 4 2 3 4 4 2 1 42))) (.n4 680 696 704 (.l8 2 42 4 1 3 4 4 1) (.n2 688 (.l8 3 42 4 2 1 42 42 42) (.l8 1 42 4 2 2 42 4 2)) (.l8 4 3 2 4 42 1 3 4) (.n2 712 (.l8 4 2 1 42 42 1 1 42) (.l8 42 42 2 4 4 2 2 42)))))
def classOrbRaw (z : Fin 720) : Nat := classOrbRawTree.get z.val
def s6ClassOrb (z : Fin 720) : Option (Fin 42) := optFin42 (classOrbRaw z)

def conjToClassRepTree : QTreeNat := (.n4 176 360 536 (.n4 40 88 128 (.n4 8 16 24 (.l8 0 0 0 0 0 0 0 0) (.l8 0 0 0 0 0 0 0 0) (.l8 0 0 0 0 0 0 0 0) (.n2 32 (.l8 0 0 0 0 0 0 0 0) (.l8 0 0 1 0 0 4 0 0))) (.n4 48 64 72 (.l8 0 2 5 0 0 0 3 0) (.n2 56 (.l8 0 0 0 18 19 0 0 0) (.l8 0 0 0 0 0 0 0 6)) (.l8 13 0 0 0 7 0 0 12) (.n2 80 (.l8 0 22 0 0 0 20 0 0) (.l8 0 0 0 0 0 16 0 0))) (.n4 96 104 112 (.l8 0 8 10 0 0 14 0 0) (.l8 23 0 0 0 21 0 0 0) (.l8 0 0 0 0 17 0 0 0) (.n2 120 (.l8 9 0 0 11 15 0 0 0) (.l8 0 0 0 0 0 0 0 0))) (.n4 136 152 160 (.l8 0 0 1 0 0 4 0 0) (.n2 144 (.l8 0 2 5 0 0 0 3 0) (.l8 0 0 0 0 1 0 0 304)) (.l8 153 0 1 152 155 4 0 150) (.n2 168 (.l8 301 2 5 154 151 0 3 300) (.l8 0 310 165 18 19 164 0 0)))) (.n4 216 264 312 (.n4 184 192 200 (.l8 0 144 145 0 0 6 159 6) (.l8 13 290 7 0 7 158 291 12) (.l8 167 22 0 162 307 20 0 148) (.n2 208 (.l8 0 0 0 146 161 16 0 288) (.l8 8 8 10 293 10 14 0 156))) (.n4 224 240 248 (.l8 23 166 163 0 21 306 149 0) (.n2 232 (.l8 0 0 147 0 17 160 289 0) (.l8 9 9 292 11 15 11 157 0)) (.l8 0 0 0 24 25 0 0 352) (.n2 256 (.l8 225 96 97 224 227 100 0 222) (.l8 349 98 101 226 223 0 99 348))) (.n4 272 288 296 (.l8 0 0 0 0 0 0 0 0) (.n2 280 (.l8 0 120 121 0 0 124 0 0) (.l8 0 122 125 0 0 0 123 0)) (.l8 0 0 0 24 25 0 0 328) (.n2 304 (.l8 177 24 25 176 203 76 0 246) (.l8 50 50 77 202 247 0 51 51))) (.n4 320 336 344 (.l8 0 28 0 0 0 26 179 28) (.n2 328 (.l8 0 174 325 26 0 48 201 48) (.l8 73 248 250 53 75 53 199 0)) (.l8 29 0 0 0 27 0 29 178) (.n2 352 (.l8 175 0 27 324 49 0 49 200) (.l8 249 72 52 251 52 74 0 198)))) (.n4 400 448 488 (.n4 368 376 384 (.l8 0 358 237 114 115 236 0 0) (.l8 0 216 217 0 0 30 231 102) (.l8 109 338 31 0 103 230 339 108) (.n2 392 (.l8 0 0 0 138 139 0 0 0) (.l8 0 0 0 0 0 0 0 126))) (.n4 408 424 432 (.l8 133 0 0 0 127 0 0 132) (.n2 416 (.l8 0 334 213 90 91 212 0 0) (.l8 0 240 241 0 0 30 183 30)) (.l8 61 61 31 0 31 182 60 60) (.n2 440 (.l8 189 42 0 54 260 67 0 42) (.l8 207 54 85 67 0 0 0 168))) (.n4 456 464 472 (.l8 193 0 0 36 315 36 79 254) (.l8 43 188 55 0 66 261 43 0) (.l8 55 206 66 84 0 0 169 0) (.n2 480 (.l8 0 192 37 0 37 314 255 78) (.l8 239 118 0 234 355 116 0 220))) (.n4 496 512 520 (.l8 0 0 0 218 233 112 0 336) (.n2 504 (.l8 32 104 106 341 34 110 0 228) (.l8 0 142 0 0 0 140 0 0)) (.l8 0 0 0 0 0 136 0 0) (.n2 528 (.l8 0 128 130 0 0 134 0 0) (.l8 215 94 0 210 331 92 0 244)))) (.n4 576 624 672 (.n4 544 552 560 (.l8 0 0 0 242 185 64 0 64) (.l8 32 32 34 62 34 62 0 180) (.l8 0 258 191 70 44 56 209 88) (.n2 568 (.l8 0 70 44 56 0 196 0 0) (.l8 0 170 317 82 0 252 38 38))) (.n4 584 600 608 (.l8 58 68 46 263 186 0 58 68) (.n2 592 (.l8 46 86 0 204 172 0 0 194) (.l8 0 0 40 257 40 80 0 312)) (.l8 119 238 235 0 117 354 221 0) (.n2 616 (.l8 0 0 219 0 113 232 337 0) (.l8 105 33 340 107 111 35 229 0))) (.n4 632 648 656 (.l8 143 0 0 0 141 0 0 0) (.n2 640 (.l8 0 0 0 0 137 0 0 0) (.l8 129 0 0 131 135 0 0 0)) (.l8 95 214 211 0 93 330 245 0) (.n2 664 (.l8 0 0 243 0 65 184 65 0) (.l8 33 33 63 35 63 35 181 0))) (.n4 680 696 704 (.l8 259 0 71 190 57 45 89 208) (.n2 688 (.l8 71 0 57 45 197 0 0 0) (.l8 171 0 83 316 253 0 39 39)) (.l8 69 59 262 47 0 187 69 59) (.n2 712 (.l8 87 47 205 0 0 173 195 0) (.l8 0 0 256 41 81 41 313 0)))))
def conjToClassRep (z : Fin 720) : Fin 720 := fin720 (conjToClassRepTree.get z.val)

def s6ClsRepTree : QTreeNat := (.n4 10 21 31 (.n4 2 5 7 (.n2 1 (.l 0) (.l 33)) (.n2 3 (.l 129) (.n2 4 (.l 147) (.l 153))) (.n2 6 (.l 0) (.l 0)) (.n2 8 (.l 0) (.n2 9 (.l 0) (.l 0)))) (.n4 12 15 18 (.n2 11 (.l 0) (.l 0)) (.n2 13 (.l 0) (.n2 14 (.l 0) (.l 0))) (.n2 16 (.l 0) (.n2 17 (.l 0) (.l 0))) (.n2 19 (.l 0) (.n2 20 (.l 0) (.l 0)))) (.n4 23 26 28 (.n2 22 (.l 0) (.l 0)) (.n2 24 (.l 0) (.n2 25 (.l 0) (.l 0))) (.n2 27 (.l 0) (.l 0)) (.n2 29 (.l 0) (.n2 30 (.l 0) (.l 0)))) (.n4 33 36 39 (.n2 32 (.l 0) (.l 0)) (.n2 34 (.l 0) (.n2 35 (.l 0) (.l 0))) (.n2 37 (.l 0) (.n2 38 (.l 0) (.l 0))) (.n2 40 (.l 0) (.n2 41 (.l 0) (.l 0)))))
def s6ClsRep (r : Fin 42) : Fin 720 := fin720 (s6ClsRepTree.get r.val)

def s6ClsSizeTree : QTreeNat := (.n4 10 21 31 (.n4 2 5 7 (.n2 1 (.l 1) (.l 144)) (.n2 3 (.l 90) (.n2 4 (.l 40) (.l 120))) (.n2 6 (.l 0) (.l 0)) (.n2 8 (.l 0) (.n2 9 (.l 0) (.l 0)))) (.n4 12 15 18 (.n2 11 (.l 0) (.l 0)) (.n2 13 (.l 0) (.n2 14 (.l 0) (.l 0))) (.n2 16 (.l 0) (.n2 17 (.l 0) (.l 0))) (.n2 19 (.l 0) (.n2 20 (.l 0) (.l 0)))) (.n4 23 26 28 (.n2 22 (.l 0) (.l 0)) (.n2 24 (.l 0) (.n2 25 (.l 0) (.l 0))) (.n2 27 (.l 0) (.l 0)) (.n2 29 (.l 0) (.n2 30 (.l 0) (.l 0)))) (.n4 33 36 39 (.n2 32 (.l 0) (.l 0)) (.n2 34 (.l 0) (.n2 35 (.l 0) (.l 0))) (.n2 37 (.l 0) (.n2 38 (.l 0) (.l 0))) (.n2 40 (.l 0) (.n2 41 (.l 0) (.l 0)))))
def s6ClsSize (r : Fin 42) : Int := Int.ofNat (s6ClsSizeTree.get r.val)

def redPairOrb1Tree : QTreeNat := (.n4 176 360 536 (.n4 40 88 128 (.n4 8 16 24 (.l8 1 42 42 42 42 42 42 42) (.l8 42 42 42 42 42 42 42 42) (.l8 42 42 42 42 42 42 42 42) (.n2 32 (.l8 42 42 42 42 42 42 42 42) (.l8 42 1 42 42 42 42 42 42))) (.n4 48 64 72 (.l8 42 42 42 42 42 42 42 42) (.n2 56 (.l8 42 42 42 42 5 42 42 42) (.l8 42 42 42 42 42 42 42 42)) (.l8 6 42 42 42 5 42 42 42) (.n2 80 (.l8 42 42 42 42 42 5 42 42) (.l8 42 42 42 42 42 42 42 42))) (.n4 96 104 112 (.l8 42 42 6 42 42 42 42 42) (.l8 6 42 42 42 42 42 42 42) (.l8 42 42 42 42 42 42 42 42) (.n2 120 (.l8 42 42 42 5 5 42 42 42) (.l8 42 42 42 42 42 42 42 42))) (.n4 136 152 160 (.l8 42 42 7 42 42 8 42 42) (.n2 144 (.l8 42 9 10 42 42 42 11 42) (.l8 42 42 42 42 12 42 42 42)) (.l8 42 42 42 42 13 42 42 42) (.n2 168 (.l8 14 42 42 15 15 42 42 42) (.l8 42 7 15 42 16 11 42 42)))) (.n4 216 264 312 (.n4 184 192 200 (.l8 42 42 7 42 42 17 12 42) (.l8 18 10 19 42 16 7 20 42) (.l8 14 42 42 15 21 22 42 23) (.n2 208 (.l8 42 42 42 8 15 42 42 42) (.l8 24 42 25 26 21 42 42 11))) (.n4 224 240 248 (.l8 18 24 20 42 42 8 17 42) (.n2 232 (.l8 42 42 15 42 42 27 11 42) (.l8 42 42 26 28 22 9 8 42)) (.l8 42 42 42 42 9 42 42 42) (.n2 256 (.l8 42 42 42 42 7 42 42 42) (.l8 10 42 42 11 8 42 42 42))) (.n4 272 288 296 (.l8 42 42 42 42 42 42 42 42) (.n2 280 (.l8 42 42 13 42 42 15 42 42) (.l8 42 12 14 42 42 42 15 42)) (.l8 42 42 42 42 9 42 42 8) (.n2 304 (.l8 27 42 28 8 11 42 42 20) (.l8 17 18 22 15 26 42 42 24))) (.n4 320 336 344 (.l8 42 11 42 42 42 8 24 42) (.n2 328 (.l8 42 15 26 22 42 42 15 42) (.l8 42 14 21 42 25 21 23 42)) (.l8 10 42 42 42 7 42 18 20) (.n2 352 (.l8 17 42 42 11 12 42 42 15) (.l8 42 42 16 7 19 16 42 7)))) (.n4 400 448 488 (.n4 368 376 384 (.l8 42 11 15 42 16 7 42 42) (.l8 42 42 12 42 42 24 8 42) (.l8 18 20 21 42 22 15 14 42) (.n2 392 (.l8 42 42 42 42 7 42 42 42) (.l8 42 42 42 42 42 42 42 27))) (.n4 408 424 432 (.l8 11 42 42 42 24 42 42 15) (.n2 416 (.l8 42 42 42 42 42 42 42 42) (.l8 42 42 7 42 42 42 15 42)) (.l8 42 17 8 42 42 23 42 42) (.n2 440 (.l8 11 42 42 42 10 42 42 7) (.l8 20 42 16 19 42 42 42 15))) (.n4 456 464 472 (.l8 15 42 42 11 21 25 42 26) (.l8 42 8 9 42 42 42 10 42) (.l8 18 17 12 42 42 42 14 42) (.n2 480 (.l8 42 13 9 42 22 26 8 28) (.l8 17 42 42 13 26 28 42 15))) (.n4 496 512 520 (.l8 42 42 42 27 23 42 42 42) (.n2 504 (.l8 17 42 25 26 19 42 42 15) (.l8 42 15 42 42 42 8 42 42)) (.l8 42 42 42 42 42 42 42 42) (.n2 528 (.l8 42 15 11 42 42 20 42 42) (.l8 15 42 42 42 20 42 42 42)))) (.n4 576 624 672 (.n4 544 552 560 (.l8 42 42 42 8 42 42 42 42) (.l8 42 42 42 42 11 42 42 15) (.l8 42 14 7 42 18 24 8 42) (.n2 568 (.l8 42 12 9 22 42 42 42 42) (.l8 42 11 10 42 42 21 7 16))) (.n4 584 600 608 (.l8 21 22 16 11 12 42 42 9) (.n2 592 (.l8 10 18 42 14 7 42 42 24) (.l8 42 42 42 42 8 42 42 7)) (.l8 18 14 24 42 42 7 20 42) (.n2 616 (.l8 42 42 15 42 42 15 8 42) (.l8 42 42 21 16 22 12 11 42))) (.n4 632 648 656 (.l8 17 42 42 42 23 42 42 42) (.n2 640 (.l8 42 42 42 42 15 42 42 42) (.l8 42 42 42 7 8 42 42 42)) (.l8 42 15 27 42 42 42 11 42) (.n2 664 (.l8 42 42 42 42 42 42 42 42) (.l8 42 42 24 42 42 7 42 42))) (.n4 680 696 704 (.l8 26 42 28 13 17 42 22 12) (.n2 688 (.l8 9 42 42 8 8 42 42 42) (.l8 42 42 18 14 10 42 42 9)) (.l8 25 19 26 42 42 15 21 16) (.n2 712 (.l8 42 10 7 42 42 15 11 42) (.l8 42 42 20 42 42 11 42 42)))))
def redPairOrb2Tree : QTreeNat := (.n4 176 360 536 (.n4 40 88 128 (.n4 8 16 24 (.l8 2 42 42 42 42 42 42 42) (.l8 42 42 42 42 42 42 42 42) (.l8 42 42 42 42 42 42 42 42) (.n2 32 (.l8 42 42 42 42 42 42 42 42) (.l8 42 42 7 42 42 11 42 42))) (.n4 48 64 72 (.l8 42 9 10 42 42 42 8 42) (.n2 56 (.l8 42 42 42 42 9 42 42 42) (.l8 42 42 42 42 42 42 42 8)) (.l8 11 42 42 42 10 42 42 7) (.n2 80 (.l8 42 7 42 42 42 8 42 42) (.l8 42 42 42 42 42 42 42 42))) (.n4 96 104 112 (.l8 42 11 9 42 42 10 42 42) (.l8 10 42 42 42 11 42 42 42) (.l8 42 42 42 42 8 42 42 42) (.n2 120 (.l8 42 42 42 7 9 42 42 42) (.l8 42 42 42 42 42 42 42 42))) (.n4 136 152 160 (.l8 42 2 42 42 42 42 42 42) (.n2 144 (.l8 42 42 42 42 42 42 42 42) (.l8 42 42 42 42 9 42 42 42)) (.l8 42 42 42 42 7 42 42 42) (.n2 168 (.l8 10 42 42 8 11 42 42 42) (.l8 42 42 42 42 42 42 42 42)))) (.n4 216 264 312 (.n4 184 192 200 (.l8 42 42 7 42 42 42 8 42) (.l8 42 10 9 42 42 11 42 42) (.l8 11 42 42 42 10 42 42 42) (.n2 208 (.l8 42 42 42 8 42 42 42 42) (.l8 42 42 42 42 9 42 42 7))) (.n4 224 240 248 (.l8 42 7 8 42 42 42 11 42) (.n2 232 (.l8 42 42 42 42 42 42 42 42) (.l8 42 42 10 42 42 9 42 42)) (.l8 42 42 42 42 9 42 42 42) (.n2 256 (.l8 42 42 42 42 7 42 42 42) (.l8 10 42 42 8 11 42 42 42))) (.n4 272 288 296 (.l8 42 42 42 42 42 42 42 42) (.n2 280 (.l8 42 42 7 42 42 11 42 42) (.l8 42 9 10 42 42 42 8 42)) (.l8 42 42 42 42 29 42 42 10) (.n2 304 (.l8 20 42 30 10 21 42 42 26) (.l8 31 32 32 26 31 42 42 21))) (.n4 320 336 344 (.l8 42 26 42 42 42 33 26 42) (.n2 328 (.l8 42 14 34 35 42 42 14 42) (.l8 42 26 33 42 35 34 26 42)) (.l8 31 42 42 42 26 42 32 21) (.n2 352 (.l8 26 42 42 10 21 42 42 20) (.l8 42 42 32 29 31 30 42 10)))) (.n4 400 448 488 (.n4 368 376 384 (.l8 42 42 42 42 42 42 42 42) (.l8 42 42 7 42 42 42 8 42) (.l8 42 10 9 42 42 11 42 42) (.n2 392 (.l8 42 42 42 42 9 42 42 42) (.l8 42 42 42 42 42 42 42 8))) (.n4 408 424 432 (.l8 11 42 42 42 10 42 42 7) (.n2 416 (.l8 42 10 20 42 30 10 42 42) (.l8 42 42 29 42 42 26 21 42)) (.l8 32 31 31 42 32 26 21 42) (.n2 440 (.l8 10 42 42 21 26 32 42 42) (.l8 26 42 42 31 42 42 42 20))) (.n4 456 464 472 (.l8 21 42 42 29 10 30 32 31) (.l8 35 14 34 42 42 26 33 42) (.l8 42 26 42 42 42 42 26 42) (.n2 480 (.l8 42 14 26 42 42 34 33 35) (.l8 11 42 42 42 10 42 42 42))) (.n4 496 512 520 (.l8 42 42 42 8 42 42 42 42) (.n2 504 (.l8 42 42 42 42 9 42 42 7) (.l8 42 7 42 42 42 8 42 42)) (.l8 42 42 42 42 42 42 42 42) (.n2 528 (.l8 42 11 9 42 42 10 42 42) (.l8 26 42 42 14 34 35 42 26)))) (.n4 576 624 672 (.n4 544 552 560 (.l8 42 42 42 33 14 42 42 42) (.l8 26 42 35 34 33 42 42 26) (.l8 42 42 26 42 42 31 10 42) (.n2 568 (.l8 42 21 26 32 42 20 42 42) (.l8 42 21 10 30 42 29 31 32))) (.n4 584 600 608 (.l8 31 42 30 31 20 42 32 21) (.n2 592 (.l8 29 32 42 21 10 42 42 26) (.l8 42 42 42 26 42 42 42 10)) (.l8 42 7 8 42 42 42 11 42) (.n2 616 (.l8 42 42 42 42 42 42 42 42) (.l8 42 42 10 42 42 9 42 42))) (.n4 632 648 656 (.l8 10 42 42 42 11 42 42 42) (.n2 640 (.l8 42 42 42 42 8 42 42 42) (.l8 42 42 42 7 9 42 42 42)) (.l8 32 21 26 42 42 10 31 42) (.n2 664 (.l8 42 42 26 42 42 20 21 42) (.l8 42 42 31 30 32 29 10 42))) (.n4 680 696 704 (.l8 33 42 42 26 42 42 35 14) (.n2 688 (.l8 34 42 42 26 26 42 42 42) (.l8 14 42 42 34 26 42 35 33)) (.l8 32 21 29 32 42 21 31 42) (.n2 712 (.l8 30 31 20 42 42 26 10 42) (.l8 42 42 42 42 42 26 10 42)))))
def redPairOrb3Tree : QTreeNat := (.n4 176 360 536 (.n4 40 88 128 (.n4 8 16 24 (.l8 3 42 42 42 42 42 42 42) (.l8 42 42 42 42 42 42 42 42) (.l8 42 42 42 42 42 42 42 42) (.n2 32 (.l8 42 42 42 42 42 42 42 42) (.l8 42 42 12 42 42 42 42 42))) (.n4 48 64 72 (.l8 42 12 12 42 42 42 42 42) (.n2 56 (.l8 42 42 42 42 9 42 42 42) (.l8 42 42 42 42 42 42 42 17)) (.l8 21 42 42 42 19 42 42 24) (.n2 80 (.l8 42 42 42 42 42 9 42 42) (.l8 42 42 42 42 42 24 42 42))) (.n4 96 104 112 (.l8 42 19 17 42 42 21 42 42) (.l8 9 42 42 42 42 42 42 42) (.l8 42 42 42 42 21 42 42 42) (.n2 120 (.l8 17 42 42 19 24 42 42 42) (.l8 42 42 42 42 42 42 42 42))) (.n4 136 152 160 (.l8 42 42 9 42 42 42 42 42) (.n2 144 (.l8 42 9 9 42 42 42 42 42) (.l8 42 42 42 3 42 42 42 42)) (.l8 42 42 42 42 42 42 42 42) (.n2 168 (.l8 42 42 42 42 42 42 42 42) (.l8 42 42 42 42 42 42 42 42)))) (.n4 216 264 312 (.n4 184 192 200 (.l8 42 42 12 42 42 42 17 42) (.l8 42 21 19 42 42 24 42 42) (.l8 42 42 42 42 42 42 42 42) (.n2 208 (.l8 42 42 42 12 24 42 42 42) (.l8 19 42 42 21 42 42 42 17))) (.n4 224 240 248 (.l8 42 42 42 42 42 42 12 42) (.n2 232 (.l8 42 42 42 42 42 17 21 42) (.l8 42 42 42 42 42 19 24 42)) (.l8 42 42 42 42 36 42 42 9) (.n2 256 (.l8 12 42 37 9 9 42 42 12) (.l8 9 37 37 12 9 42 42 9))) (.n4 272 288 296 (.l8 42 42 42 42 42 42 42 42) (.n2 280 (.l8 42 42 9 42 42 42 42 42) (.l8 42 9 9 42 42 42 42 42)) (.l8 42 42 42 42 9 42 42 9) (.n2 304 (.l8 12 42 37 9 21 42 42 21) (.l8 38 39 39 19 34 42 42 19))) (.n4 320 336 344 (.l8 42 42 42 42 42 9 9 42) (.n2 328 (.l8 42 12 9 37 42 19 19 42) (.l8 39 34 21 39 42 38 21 42)) (.l8 9 42 42 42 42 42 37 12) (.n2 352 (.l8 9 42 42 9 38 42 39 21) (.l8 21 42 42 34 19 39 42 19)))) (.n4 400 448 488 (.n4 368 376 384 (.l8 42 9 12 42 37 9 42 42) (.l8 42 42 9 42 42 19 19 42) (.l8 39 34 38 42 39 21 21 42) (.n2 392 (.l8 42 42 42 42 12 42 42 42) (.l8 42 42 42 42 42 42 42 24))) (.n4 408 424 432 (.l8 19 42 42 42 21 42 42 17) (.n2 416 (.l8 42 42 42 42 42 42 42 42) (.l8 42 42 9 42 42 42 24 42)) (.l8 42 19 21 42 42 17 42 42) (.n2 440 (.l8 17 42 42 42 21 42 42 21) (.l8 21 42 39 38 42 42 42 17))) (.n4 456 464 472 (.l8 21 42 42 31 31 40 42 31) (.l8 42 24 19 42 42 42 34 42) (.l8 39 19 19 42 42 42 19 42) (.n2 480 (.l8 42 24 31 42 41 31 31 41) (.l8 9 42 42 12 9 37 42 42))) (.n4 496 512 520 (.l8 42 42 42 9 21 42 42 21) (.n2 504 (.l8 38 39 42 34 19 39 42 19) (.l8 42 42 42 42 42 12 42 42)) (.l8 42 42 42 42 42 17 42 42) (.n2 528 (.l8 42 21 24 42 42 19 42 42) (.l8 42 42 42 42 42 42 42 42)))) (.n4 576 624 672 (.n4 544 552 560 (.l8 42 42 42 9 17 42 42 42) (.l8 21 42 42 19 42 42 42 24) (.l8 42 42 24 42 42 19 19 42) (.n2 568 (.l8 42 19 34 39 42 24 42 42) (.l8 42 19 31 41 42 31 31 41))) (.n4 584 600 608 (.l8 42 42 42 21 17 42 42 38) (.n2 592 (.l8 21 39 42 21 17 42 42 21) (.l8 42 42 40 31 31 42 42 31)) (.l8 37 12 9 42 42 9 9 42) (.n2 616 (.l8 42 42 42 42 39 19 34 42) (.l8 42 19 21 39 42 38 21 42))) (.n4 632 648 656 (.l8 12 42 42 42 42 42 42 42) (.n2 640 (.l8 42 42 42 42 19 42 42 42) (.l8 24 42 42 21 17 42 42 42)) (.l8 42 42 42 42 42 42 9 42) (.n2 664 (.l8 42 42 42 42 42 24 19 42) (.l8 42 42 42 42 42 21 17 42))) (.n4 680 696 704 (.l8 21 42 42 17 42 42 39 21) (.n2 688 (.l8 38 42 42 21 21 42 42 42) (.l8 17 42 42 31 31 42 40 31)) (.l8 42 19 42 42 42 24 19 39) (.n2 712 (.l8 42 34 19 42 42 19 24 42) (.l8 42 42 31 41 41 31 31 42)))))
def redPairOrb4Tree : QTreeNat := (.n4 176 360 536 (.n4 40 88 128 (.n4 8 16 24 (.l8 4 42 42 42 42 42 42 42) (.l8 42 42 42 42 42 42 42 42) (.l8 42 42 42 42 42 42 42 42) (.n2 32 (.l8 42 42 42 42 42 42 42 42) (.l8 42 42 42 42 42 42 42 42))) (.n4 48 64 72 (.l8 42 42 42 42 42 42 42 42) (.n2 56 (.l8 42 42 42 42 28 42 42 42) (.l8 42 42 42 42 42 42 42 42)) (.l8 25 42 42 42 16 42 42 42) (.n2 80 (.l8 42 42 42 42 42 22 42 42) (.l8 42 42 42 42 42 42 42 42))) (.n4 96 104 112 (.l8 42 42 18 42 42 42 42 42) (.l8 18 42 42 42 42 42 42 42) (.l8 42 42 42 42 42 42 42 42) (.n2 120 (.l8 42 42 42 16 22 42 42 42) (.l8 42 42 42 42 42 42 42 42))) (.n4 136 152 160 (.l8 42 42 42 42 42 42 42 42) (.n2 144 (.l8 42 42 42 42 42 42 42 42) (.l8 42 42 42 42 42 42 42 42)) (.l8 42 4 42 42 42 42 42 42) (.n2 168 (.l8 42 42 42 42 42 42 42 42) (.l8 42 42 42 42 16 42 42 42)))) (.n4 216 264 312 (.n4 184 192 200 (.l8 42 42 42 42 42 42 42 42) (.l8 18 42 42 42 28 42 42 42) (.l8 42 42 42 42 42 22 42 42) (.n2 208 (.l8 42 42 42 42 42 42 42 42) (.l8 42 42 18 42 42 42 42 42))) (.n4 224 240 248 (.l8 25 42 42 42 42 42 42 42) (.n2 232 (.l8 42 42 42 42 42 42 42 42) (.l8 42 42 42 16 22 42 42 42)) (.l8 42 42 42 42 37 42 42 42) (.n2 256 (.l8 42 42 28 42 28 22 42 42) (.l8 35 37 35 22 22 42 22 42))) (.n4 272 288 296 (.l8 42 42 42 42 42 42 42 42) (.n2 280 (.l8 42 42 42 42 42 42 42 42) (.l8 42 42 42 42 42 42 42 42)) (.l8 42 42 42 42 30 42 42 42) (.n2 304 (.l8 42 42 37 42 25 18 42 42) (.l8 40 18 32 25 35 42 18 42))) (.n4 320 336 344 (.l8 42 42 42 42 42 35 16 16) (.n2 328 (.l8 42 42 30 28 42 42 42 42) (.l8 18 42 32 32 39 42 25 42)) (.l8 32 42 42 42 42 42 30 16) (.n2 352 (.l8 28 42 16 42 42 42 22 42) (.l8 42 42 39 30 41 16 42 42)))) (.n4 400 448 488 (.n4 368 376 384 (.l8 42 42 42 42 30 42 42 42) (.l8 42 42 16 42 42 42 22 28) (.l8 32 30 39 42 41 16 42 16) (.n2 392 (.l8 42 42 42 42 16 42 42 42) (.l8 42 42 42 42 42 42 42 42))) (.n4 408 424 432 (.l8 25 42 42 42 22 42 42 42) (.n2 416 (.l8 42 42 42 42 16 42 42 42) (.l8 42 42 42 42 42 42 42 42)) (.l8 18 42 42 42 22 42 42 42) (.n2 440 (.l8 18 18 42 42 32 39 42 42) (.l8 42 42 32 42 42 42 42 42))) (.n4 456 464 472 (.l8 25 42 42 32 32 18 32 42) (.l8 32 18 39 42 18 42 42 42) (.l8 35 42 42 42 42 42 22 42) (.n2 480 (.l8 42 42 32 42 39 42 35 22) (.l8 18 25 42 42 32 35 42 42))) (.n4 496 512 520 (.l8 42 42 42 28 42 42 42 42) (.n2 504 (.l8 42 16 32 42 39 30 42 16) (.l8 42 42 42 42 42 22 42 42)) (.l8 42 42 42 42 42 42 42 42) (.n2 528 (.l8 42 42 18 42 42 42 42 42) (.l8 42 42 42 42 42 22 42 42)))) (.n4 576 624 672 (.n4 544 552 560 (.l8 42 42 42 42 42 42 42 42) (.l8 42 42 18 42 42 42 42 42) (.l8 42 42 16 16 39 41 22 22) (.n2 568 (.l8 42 42 35 22 42 42 42 42) (.l8 42 42 32 39 42 42 30 16))) (.n4 584 600 608 (.l8 42 32 32 32 18 42 32 39) (.n2 592 (.l8 32 25 42 42 18 42 42 42) (.l8 42 42 18 42 42 42 42 42)) (.l8 40 18 18 42 25 42 18 42) (.n2 616 (.l8 42 42 42 42 25 42 42 42) (.l8 42 42 32 30 35 37 42 42))) (.n4 632 648 656 (.l8 18 42 42 42 42 42 42 42) (.n2 640 (.l8 42 42 42 42 42 42 42 42) (.l8 42 42 42 16 28 42 42 42)) (.l8 25 42 42 42 42 42 42 42) (.n2 664 (.l8 42 42 42 42 42 42 42 42) (.l8 42 42 42 28 16 42 42 42))) (.n4 680 696 704 (.l8 32 42 30 28 42 22 35 22) (.n2 688 (.l8 37 42 28 42 42 42 42 42) (.l8 42 42 32 35 30 42 37 42)) (.l8 32 39 42 35 42 22 39 41) (.n2 712 (.l8 30 42 16 42 42 22 16 42) (.l8 42 42 42 22 16 42 42 42)))))

def redPairOrbRawNat (k : Nat) (yv : Nat) : Nat :=
  match k with
  | 0 => classOrbRawTree.get yv
  | 1 => redPairOrb1Tree.get yv
  | 2 => redPairOrb2Tree.get yv
  | 3 => redPairOrb3Tree.get yv
  | _ => redPairOrb4Tree.get yv

def redPairOrbRaw (k : Fin 5) (y : Fin 720) : Nat := redPairOrbRawNat k.val y.val
def redPairOrb (k : Fin 5) (y : Fin 720) : Option (Fin 42) := optFin42 (redPairOrbRaw k y)

def s6PairOrb (z1 z2 : Fin 720) : Option (Fin 42) :=
  match s6ClassOrb z1 with
  | none => none
  | some r1 => if hr : r1.val < 5 then redPairOrb ⟨r1.val, hr⟩ (s6Group.conj (conjToClassRep z1) z2) else none

def s6PairOrbRawFast (z1 z2 : Fin 720) : Nat :=
  let c1 := classOrbRaw z1
  if Nat.blt c1 5 then
    redPairOrbRawNat c1 (toFin6FastRaw ((ofFin6 (conjToClassRep z1)).conj (ofFin6 z2)))
  else 42

theorem s6PairOrb_eq_optFast (z1 z2 : Fin 720) : s6PairOrb z1 z2 = optFin42 (s6PairOrbRawFast z1 z2) := by
  unfold s6PairOrb s6PairOrbRawFast s6ClassOrb optFin42
  by_cases h5 : classOrbRaw z1 < 5
  · have h42 : classOrbRaw z1 < 42 := by omega
    have hblt : Nat.blt (classOrbRaw z1) 5 = true := Nat.blt_eq.mpr h5
    simp only [h42, h5, hblt, ↓reduceDIte, ↓reduceIte]
    unfold redPairOrb redPairOrbRaw optFin42
    rw [s6Conj_val_eq_fastRaw]
  · have hblt : Nat.blt (classOrbRaw z1) 5 = false := Bool.eq_false_iff.mpr (fun ht => h5 (Nat.blt_eq.mp ht))
    simp only [hblt, Bool.false_eq_true, ↓reduceIte]
    by_cases h42 : classOrbRaw z1 < 42
    · simp [h42, h5]
    · simp [h42]

def s6OrbRepATree : QTreeNat := (.n4 10 21 31 (.n4 2 5 7 (.n2 1 (.l 0) (.l 0)) (.n2 3 (.l 0) (.n2 4 (.l 0) (.l 0))) (.n2 6 (.l 33) (.l 33)) (.n2 8 (.l 33) (.n2 9 (.l 33) (.l 33)))) (.n4 12 15 18 (.n2 11 (.l 33) (.l 33)) (.n2 13 (.l 33) (.n2 14 (.l 33) (.l 33))) (.n2 16 (.l 33) (.n2 17 (.l 33) (.l 33))) (.n2 19 (.l 33) (.n2 20 (.l 33) (.l 33)))) (.n4 23 26 28 (.n2 22 (.l 33) (.l 33)) (.n2 24 (.l 33) (.n2 25 (.l 33) (.l 33))) (.n2 27 (.l 33) (.l 33)) (.n2 29 (.l 33) (.n2 30 (.l 129) (.l 129)))) (.n4 33 36 39 (.n2 32 (.l 129) (.l 129)) (.n2 34 (.l 129) (.n2 35 (.l 129) (.l 129))) (.n2 37 (.l 147) (.n2 38 (.l 147) (.l 147))) (.n2 40 (.l 147) (.n2 41 (.l 147) (.l 147)))))
def s6OrbRepBTree : QTreeNat := (.n4 10 21 31 (.n4 2 5 7 (.n2 1 (.l 0) (.l 33)) (.n2 3 (.l 129) (.n2 4 (.l 147) (.l 153))) (.n2 6 (.l 52) (.l 64)) (.n2 8 (.l 130) (.n2 9 (.l 133) (.l 137)))) (.n4 12 15 18 (.n2 11 (.l 138) (.l 142)) (.n2 13 (.l 148) (.n2 14 (.l 156) (.l 160))) (.n2 16 (.l 163) (.n2 17 (.l 172) (.l 181))) (.n2 19 (.l 184) (.n2 20 (.l 186) (.l 190)))) (.n4 23 26 28 (.n2 22 (.l 196) (.l 197)) (.n2 24 (.l 199) (.n2 25 (.l 208) (.l 210))) (.n2 27 (.l 211) (.l 229)) (.n2 29 (.l 235) (.n2 30 (.l 292) (.l 298)))) (.n4 33 36 39 (.n2 32 (.l 304) (.l 305)) (.n2 34 (.l 317) (.n2 35 (.l 322) (.l 323))) (.n2 37 (.l 244) (.n2 38 (.l 250) (.l 304))) (.n2 40 (.l 305) (.n2 41 (.l 453) (.l 476)))))
def s6OrbRep (r : Fin 42) : Fin 720 × Fin 720 := (fin720 (s6OrbRepATree.get r.val), fin720 (s6OrbRepBTree.get r.val))

def s6OrbPairSizeTree : QTreeNat := (.n4 10 21 31 (.n4 2 5 7 (.n2 1 (.l 1) (.l 432)) (.n2 3 (.l 270) (.n2 4 (.l 120) (.l 360))) (.n2 6 (.l 720) (.l 432)) (.n2 8 (.l 4320) (.n2 9 (.l 4320) (.l 4320)))) (.n4 12 15 18 (.n2 11 (.l 4320) (.l 4320)) (.n2 13 (.l 2160) (.n2 14 (.l 720) (.l 2160))) (.n2 16 (.l 4320) (.n2 17 (.l 4320) (.l 2160))) (.n2 19 (.l 4320) (.n2 20 (.l 2160) (.l 2160)))) (.n4 23 26 28 (.n2 22 (.l 4320) (.l 4320)) (.n2 24 (.l 720) (.n2 25 (.l 2160) (.l 2160))) (.n2 27 (.l 4320) (.l 720)) (.n2 29 (.l 2160) (.n2 30 (.l 720) (.l 2160)))) (.n4 33 36 39 (.n2 32 (.l 2160) (.l 4320)) (.n2 34 (.l 720) (.n2 35 (.l 1080) (.l 2160))) (.n2 37 (.l 40) (.n2 38 (.l 1080) (.l 360))) (.n2 40 (.l 2160) (.n2 41 (.l 360) (.l 720)))))
def s6OrbPairSize (r : Fin 42) : Int := Int.ofNat (s6OrbPairSizeTree.get r.val)

def s6OrbWeightTree : QTreeNat := (.n4 10 21 31 (.n4 2 5 7 (.n2 1 (.l 4320) (.l 10)) (.n2 3 (.l 16) (.n2 4 (.l 36) (.l 12))) (.n2 6 (.l 6) (.l 10)) (.n2 8 (.l 1) (.n2 9 (.l 1) (.l 1)))) (.n4 12 15 18 (.n2 11 (.l 1) (.l 1)) (.n2 13 (.l 2) (.n2 14 (.l 6) (.l 2))) (.n2 16 (.l 1) (.n2 17 (.l 1) (.l 2))) (.n2 19 (.l 1) (.n2 20 (.l 2) (.l 2)))) (.n4 23 26 28 (.n2 22 (.l 1) (.l 1)) (.n2 24 (.l 6) (.n2 25 (.l 2) (.l 2))) (.n2 27 (.l 1) (.l 6)) (.n2 29 (.l 2) (.n2 30 (.l 6) (.l 2)))) (.n4 33 36 39 (.n2 32 (.l 2) (.l 1)) (.n2 34 (.l 6) (.n2 35 (.l 4) (.l 2))) (.n2 37 (.l 108) (.n2 38 (.l 4) (.l 12))) (.n2 40 (.l 2) (.n2 41 (.l 12) (.l 6)))))
def s6OrbWeight (r : Fin 42) : Int := Int.ofNat (s6OrbWeightTree.get r.val)

def genS : Fin 720 := fin720 120
def genC : Fin 720 := fin720 153

def genSPerm : Perm6 := ⟨c1, c0, c2, c3, c4, c5⟩
def genCPerm : Perm6 := ⟨c1, c2, c3, c4, c5, c0⟩
theorem ofFin6_genS : ofFin6 genS = genSPerm := rfl
theorem ofFin6_genC : ofFin6 genC = genCPerm := rfl

def evalGenCode : Nat → Nat → Fin 720
  | 0, _ => s6Group.e
  | fuel + 1, c =>
    if Nat.ble c 1 then s6Group.e
    else if c % 2 == 0 then s6Group.mul genS (evalGenCode fuel (c / 2))
    else s6Group.mul genC (evalGenCode fuel (c / 2))

def evalGenCodePerm : Nat → Nat → Perm6
  | 0, _ => Perm6.id
  | fuel + 1, c =>
    if Nat.ble c 1 then Perm6.id
    else if c % 2 == 0 then genSPerm.mul (evalGenCodePerm fuel (c / 2))
    else genCPerm.mul (evalGenCodePerm fuel (c / 2))

theorem ofFin6_evalGenCode : ∀ (fuel c : Nat), ofFin6 (evalGenCode fuel c) = evalGenCodePerm fuel c
  | 0, _ => ofFin6_zero
  | fuel + 1, c => by
    unfold evalGenCode evalGenCodePerm
    by_cases h1 : Nat.ble c 1 = true
    · simp only [h1, ↓reduceIte]; exact ofFin6_zero
    · simp only [h1, Bool.false_eq_true, ↓reduceIte]
      by_cases h2 : (c % 2 == 0) = true
      · simp only [h2, ↓reduceIte]; rw [ofFin6_s6Group_mul, ofFin6_genS, ofFin6_evalGenCode fuel]
      · simp only [h2, Bool.false_eq_true, ↓reduceIte]; rw [ofFin6_s6Group_mul, ofFin6_genC, ofFin6_evalGenCode fuel]

def genWordTree : QTreeNat := (.n4 176 360 536 (.n4 40 88 128 (.n4 8 16 24 (.l8 1 239 247 471 31727 60399 251 475) (.l8 491 893 62959 1757 32247 60919 62967 1773) (.l8 6901 3501 16223 30559 31583 60255 13749 120503) (.n2 32 (.l8 253 477 493 941 43871 87735 501 949) (.l8 958 6 1886 879 43951 7030 1902 887))) (.n4 48 64 72 (.l8 3451 1751 21983 14006 44475 93035 6875 224239) (.n2 56 (.l8 343 44015 44535 1781 22367 3509 685 87791) (.l8 1910 891 3766 1755 7546 3518 3798 1771)) (.l8 26 3453 11231 7006 22239 46519 3439 6877) (.n2 80 (.l8 175 23535 347 46575 12127 23391 349 14038) (.l8 693 1374 6891 46781 15066 7022 88827 2742))) (.n4 96 104 112 (.l8 3447 6893 106 11743 11999 23263 6871 13741) (.l8 95 183 187 363 24055 46583 189 365) (.l8 373 702 47863 1390 24315 46843 47867 1398) (.n2 120 (.l8 5498 2774 12207 23471 23983 46511 10970 93019) (.l8 2 367 375 727 48111 93167 379 731))) (.n4 136 152 160 (.l8 747 1405 95727 2781 48631 93687 95735 2797) (.n2 144 (.l8 10997 5549 24415 46943 47967 93023 21941 186039) (.l8 506 954 986 1882 27499 175470 1002 1898)) (.l8 479 3 943 495 87902 3515 951 503) (.n2 168 (.l8 1787 983 13803 7003 88950 64495 3547 125935) (.l8 686 28013 88951 3562 13751 7018 1370 175471)))) (.n4 216 264 312 (.n4 184 192 200 (.l8 955 507 1883 987 3773 1759 1899 1003) (.l8 13 1917 6903 3503 14061 87903 1775 3805) (.l8 350 14013 694 93039 6879 13755 698 7019) (.n2 208 (.l8 1386 687 3563 89071 7533 3511 175583 1371) (.l8 1783 3821 53 6907 7037 15093 3543 7597))) (.n4 224 240 248 (.l8 190 366 374 726 13743 27483 378 730) (.n2 232 (.l8 746 351 93151 695 13783 93563 28077 699) (.l8 2749 1387 6895 13787 14045 30133 5485 177655)) (.l8 381 733 749 1453 27487 54967 757 1461) (.n2 256 (.l8 1470 10 2910 1391 27567 11126 2926 1399) (.l8 5499 2775 13791 22198 28091 60267 10971 355311))) (.n4 272 288 296 (.l8 762 1466 1498 2906 43883 109934 1514 2922) (.n2 280 (.l8 735 5 1455 751 55134 5563 1463 759) (.l8 2811 1495 21995 11099 56182 97263 5595 191471)) (.l8 27607 14007 3818 2026 7095 3946 54999 28014) (.n2 304 (.l8 1909 1013 3765 1973 1887 991 3774 1982) (.l8 7 14 3575 1967 7031 3934 1007 1903))) (.n4 320 336 344 (.l8 13807 7007 28123 2746 3551 7611 27503 14014) (.n2 328 (.l8 56027 1373 7102 15222 3767 1975 7534 2741) (.l8 1015 1911 27 3835 54 7547 2007 3799)) (.l8 107 13815 14075 1402 7087 2778 214 27511) (.n2 352 (.l8 28027 701 14174 1389 7127 2794 14039 1397) (.l8 1375 2750 3567 7643 7023 15067 2743 5486)))) (.n4 400 448 488 (.n4 368 376 384 (.l8 215 27631 28151 2805 14175 5557 429 55023) (.l8 2934 1403 5814 2779 11642 5566 5846 2795) (.l8 42 5501 7135 11102 14047 30135 5487 10973) (.n2 392 (.l8 430 44397 56183 5610 21943 11114 858 109935) (.l8 1467 763 2907 1499 5821 2783 2923 1515))) (.n4 408 424 432 (.l8 21 2941 10999 5551 22253 55135 2799 5853) (.n2 416 (.l8 43991 22199 5866 3050 11191 5994 87767 44398) (.l8 2933 1525 5813 2997 2911 1503 5822 3006)) (.l8 11 22 5623 2991 11127 5982 1519 2927) (.n2 440 (.l8 7151 3935 14063 7869 2015 3807 14191 7870) (.l8 28015 15738 4030 7614 7531 3947 15062 7894))) (.n4 456 464 472 (.l8 2027 3819 15 29 30 58 3965 7549) (.l8 55 7671 109 15095 4015 7599 110 15223) (.l8 218 27615 5493 15198 14205 30445 28029 55007) (.n2 480 (.l8 2747 5494 2031 3823 3951 7535 5483 10966) (.l8 111 15343 219 30191 8031 15199 221 22230))) (.n4 496 512 520 (.l8 437 862 10987 30397 23258 11118 56059 1718) (.n2 504 (.l8 5495 10989 170 7647 7903 15071 10967 21933) (.l8 222 22205 438 60271 10975 21947 442 11115)) (.l8 874 431 5611 56303 11629 5559 110047 859) (.n2 528 (.l8 2807 5869 85 11003 11133 23285 5591 11693) (.l8 21999 11103 44507 1722 5599 11707 43887 22206)))) (.n4 576 624 672 (.n4 544 552 560 (.l8 88795 861 11198 23414 5815 2999 11630 1717) (.l8 1527 2935 43 5883 86 11643 3031 5847) (.l8 11247 5983 22255 11965 3039 5855 22383 11966) (.n2 568 (.l8 44399 23930 6078 11710 11627 5995 23254 11990) (.l8 3051 5867 23 45 46 90 6013 11645))) (.n4 584 600 608 (.l8 31 59 61 117 7931 15099 62 118) (.n2 592 (.l8 122 234 15739 28127 8061 15229 15741 28383) (.l8 31477 56031 4055 7639 7895 15063 15789 30125)) (.l8 63 119 123 235 15863 30199 125 237) (.n2 616 (.l8 245 446 31479 878 16123 30459 31483 886) (.l8 3450 1750 8111 15279 15791 30127 6874 60251))) (.n4 632 648 656 (.l8 126 238 246 470 21935 43867 250 474) (.n2 640 (.l8 490 223 60383 439 21975 60795 44461 443) (.l8 1725 875 10991 21979 22237 46517 3437 112119)) (.l8 171 22007 22267 890 11183 1754 342 43895) (.n2 664 (.l8 44411 445 22366 877 11223 1770 22231 885) (.l8 863 1726 5615 11739 11119 23259 1719 3438))) (.n4 680 696 704 (.l8 87 11767 173 23287 6063 11695 174 23415) (.n2 688 (.l8 346 43999 3445 23390 22397 46829 44413 87775) (.l8 1723 3446 3055 5871 5999 11631 3435 6870)) (.l8 47 91 93 181 12027 23291 94 182) (.n2 712 (.l8 186 362 23931 44511 12157 23421 23933 44767) (.l8 47861 88799 6103 11735 11991 23255 23981 46509)))))
def genWordCode (g : Fin 720) : Nat := genWordTree.get g.val

def genWordPred (g : Fin 720) : Bool := (evalGenCodePerm 20 (genWordCode g)).beq (ofFin6 g)
set_option maxRecDepth 4000 in set_option maxHeartbeats 15000000 in theorem genWord_ok_s0 : allFinSlice 720 genWordPred 0 180 (by omega) = true := by decide
set_option maxRecDepth 4000 in set_option maxHeartbeats 15000000 in theorem genWord_ok_s1 : allFinSlice 720 genWordPred 180 180 (by omega) = true := by decide
set_option maxRecDepth 4000 in set_option maxHeartbeats 15000000 in theorem genWord_ok_s2 : allFinSlice 720 genWordPred 360 180 (by omega) = true := by decide
set_option maxRecDepth 4000 in set_option maxHeartbeats 15000000 in theorem genWord_ok_s3 : allFinSlice 720 genWordPred 540 180 (by omega) = true := by decide
theorem genWord_ok_check :
    allFinFast 720 (fun g => (evalGenCodePerm 20 (genWordCode g)).beq (ofFin6 g)) 720 (Nat.le_refl 720) = true :=
  allFinFast_720_of_slices4 genWord_ok_s0 genWord_ok_s1 genWord_ok_s2 genWord_ok_s3

theorem evalGenCode_eq (g : Fin 720) : evalGenCode 20 (genWordCode g) = g :=
  ofFin6_inj _ _ ((ofFin6_evalGenCode 20 _).trans ((Perm6.beq_iff_eq _ _).mp (allFinFast_true genWord_ok_check g)))

theorem evalGenCode_conj_inv {α : Type} (f : Fin 720 → α)
    (hs : ∀ z, f (s6Group.conj genS z) = f z) (hc : ∀ z, f (s6Group.conj genC z) = f z) :
    ∀ (fuel c : Nat) (z : Fin 720), f (s6Group.conj (evalGenCode fuel c) z) = f z
  | 0, _, z => by simp only [evalGenCode, s6Group.conj_e_left]
  | fuel + 1, c, z => by
    unfold evalGenCode
    by_cases h1 : Nat.ble c 1 = true
    · simp only [h1, ↓reduceIte, s6Group.conj_e_left]
    · simp only [h1, Bool.false_eq_true, ↓reduceIte]
      by_cases h2 : (c % 2 == 0) = true
      · simp only [h2, ↓reduceIte]; rw [← s6Group.conj_conj, hs, evalGenCode_conj_inv f hs hc fuel]
      · simp only [h2, Bool.false_eq_true, ↓reduceIte]; rw [← s6Group.conj_conj, hc, evalGenCode_conj_inv f hs hc fuel]

theorem s6_conj_inv_of_gens {α : Type} (f : Fin 720 → α)
    (hs : ∀ z, f (s6Group.conj genS z) = f z) (hc : ∀ z, f (s6Group.conj genC z) = f z) :
    ∀ g z : Fin 720, f (s6Group.conj g z) = f z := fun g z => by
  rw [← evalGenCode_eq g]; exact evalGenCode_conj_inv f hs hc 20 (genWordCode g) z

-- O(720) single-pass 42-bucket histogram
def incBucket (idx : Nat) : List Int → List Int
  | [] => []
  | x :: xs => if idx == 0 then (x + 1) :: xs else x :: incBucket (idx - 1) xs

def getBucket (idx : Nat) : List Int → Int
  | [] => 0
  | x :: xs => if idx == 0 then x else getBucket (idx - 1) xs

theorem getBucket_incBucket (i j : Nat) (L : List Int) (hj : j < L.length) :
    getBucket j (incBucket i L) = getBucket j L + (if i = j then 1 else 0) := by
  induction L generalizing i j with
  | nil => simp at hj
  | cons x xs ih =>
    cases i with
    | zero => cases j <;> simp [incBucket, getBucket]
    | succ i' =>
      cases j with
      | zero => simp [incBucket, getBucket]
      | succ j' =>
        simp [incBucket, getBucket]
        rw [ih i' j' (by simp at hj; omega)]

theorem length_incBucket (i : Nat) (L : List Int) : (incBucket i L).length = L.length := by
  induction L generalizing i with
  | nil => rfl
  | cons x xs ih =>
    unfold incBucket; by_cases h : (i == 0) = true
    · simp [h]
    · simp [Bool.eq_false_iff.mpr h, ih (i - 1)]

def zeroHist42 : List Int := List.replicate 42 0
def histFin720 (f : Fin 720 → Nat) : List Int := (List.finRange 720).foldl (fun acc y => incBucket (f y) acc) zeroHist42

theorem getBucket_hist_aux (f : Fin 720 → Nat) (r : Fin 42) :
    ∀ (L : List (Fin 720)) (acc : List Int), acc.length = 42 →
      getBucket r.val (L.foldl (fun a y => incBucket (f y) a) acc) =
      getBucket r.val acc + listCountInt L (fun y => f y == r.val)
  | [], acc, _ => by simp [listCountInt]
  | y :: ys, acc, hlen => by
    simp only [List.foldl_cons]
    rw [getBucket_hist_aux f r ys (incBucket (f y) acc) (by rw [length_incBucket, hlen]),
        getBucket_incBucket (f y) r.val acc (by omega), listCountInt_cons]
    by_cases he : f y = r.val
    · simp [he]; omega
    · simp [he, beq_false_of_ne he]

theorem getBucket_replicate_zero : ∀ (n i : Nat), getBucket i (List.replicate n (0 : Int)) = 0
  | 0, _ => rfl
  | _ + 1, 0 => rfl
  | n + 1, i + 1 => by
    simp [List.replicate_succ, getBucket]
    exact getBucket_replicate_zero n i

theorem getBucket_zeroHist42 (r : Fin 42) : getBucket r.val zeroHist42 = 0 :=
  getBucket_replicate_zero 42 r.val

theorem listCountInt_finRange_eq_sumInt {N : Nat} (q : Fin N → Bool) :
    listCountInt (List.finRange N) q = sumInt (fun y : Fin N => if q y then (1 : Int) else 0) := by
  have h := sumInt_filter_eq_listCount (List.finRange N) (List.nodup_finRange N) (fun _ => true)
    (fun y => ⟨fun _ => rfl, fun _ => List.mem_finRange y⟩) q
  simpa using h.symm

theorem getBucket_histFin720 (f : Fin 720 → Nat) (r : Fin 42) :
    getBucket r.val (histFin720 f) = sumInt (fun y : Fin 720 => if f y == r.val then 1 else 0) := by
  unfold histFin720; rw [getBucket_hist_aux f r (List.finRange 720) zeroHist42 rfl, getBucket_zeroHist42, Int.zero_add]
  exact listCountInt_finRange_eq_sumInt _

def redFiberTree0 : QTreeNat := (.n4 10 21 31 (.n4 2 5 7 (.n2 1 (.l 1) (.l 144)) (.n2 3 (.l 90) (.n2 4 (.l 40) (.l 120))) (.n2 6 (.l 0) (.l 0)) (.n2 8 (.l 0) (.n2 9 (.l 0) (.l 0)))) (.n4 12 15 18 (.n2 11 (.l 0) (.l 0)) (.n2 13 (.l 0) (.n2 14 (.l 0) (.l 0))) (.n2 16 (.l 0) (.n2 17 (.l 0) (.l 0))) (.n2 19 (.l 0) (.n2 20 (.l 0) (.l 0)))) (.n4 23 26 28 (.n2 22 (.l 0) (.l 0)) (.n2 24 (.l 0) (.n2 25 (.l 0) (.l 0))) (.n2 27 (.l 0) (.l 0)) (.n2 29 (.l 0) (.n2 30 (.l 0) (.l 0)))) (.n4 33 36 39 (.n2 32 (.l 0) (.l 0)) (.n2 34 (.l 0) (.n2 35 (.l 0) (.l 0))) (.n2 37 (.l 0) (.n2 38 (.l 0) (.l 0))) (.n2 40 (.l 0) (.n2 41 (.l 0) (.l 0)))))
def redFiberTree1 : QTreeNat := (.n4 10 21 31 (.n4 2 5 7 (.n2 1 (.l 0) (.l 2)) (.n2 3 (.l 0) (.n2 4 (.l 0) (.l 0))) (.n2 6 (.l 5) (.l 3)) (.n2 8 (.l 20) (.n2 9 (.l 20) (.l 10)))) (.n4 12 15 18 (.n2 11 (.l 10) (.l 20)) (.n2 13 (.l 10) (.n2 14 (.l 5) (.l 10))) (.n2 16 (.l 30) (.n2 17 (.l 10) (.l 10))) (.n2 19 (.l 10) (.n2 20 (.l 5) (.l 10)))) (.n4 23 26 28 (.n2 22 (.l 10) (.l 10)) (.n2 24 (.l 5) (.n2 25 (.l 10) (.l 5))) (.n2 27 (.l 10) (.l 5)) (.n2 29 (.l 5) (.n2 30 (.l 0) (.l 0)))) (.n4 33 36 39 (.n2 32 (.l 0) (.l 0)) (.n2 34 (.l 0) (.n2 35 (.l 0) (.l 0))) (.n2 37 (.l 0) (.n2 38 (.l 0) (.l 0))) (.n2 40 (.l 0) (.n2 41 (.l 0) (.l 0)))))
def redFiberTree2 : QTreeNat := (.n4 10 21 31 (.n4 2 5 7 (.n2 1 (.l 0) (.l 0)) (.n2 3 (.l 2) (.n2 4 (.l 0) (.l 0))) (.n2 6 (.l 0) (.l 0)) (.n2 8 (.l 16) (.n2 9 (.l 16) (.l 16)))) (.n4 12 15 18 (.n2 11 (.l 32) (.l 16)) (.n2 13 (.l 0) (.n2 14 (.l 0) (.l 8))) (.n2 16 (.l 0) (.n2 17 (.l 0) (.l 0))) (.n2 19 (.l 0) (.n2 20 (.l 0) (.l 8)))) (.n4 23 26 28 (.n2 22 (.l 16) (.l 0)) (.n2 24 (.l 0) (.n2 25 (.l 0) (.l 0))) (.n2 27 (.l 32) (.l 0)) (.n2 29 (.l 0) (.n2 30 (.l 8) (.l 8)))) (.n4 33 36 39 (.n2 32 (.l 16) (.l 16)) (.n2 34 (.l 8) (.n2 35 (.l 8) (.l 8))) (.n2 37 (.l 0) (.n2 38 (.l 0) (.l 0))) (.n2 40 (.l 0) (.n2 41 (.l 0) (.l 0)))))
def redFiberTree3 : QTreeNat := (.n4 10 21 31 (.n4 2 5 7 (.n2 1 (.l 0) (.l 0)) (.n2 3 (.l 0) (.n2 4 (.l 2) (.l 0))) (.n2 6 (.l 0) (.l 0)) (.n2 8 (.l 0) (.n2 9 (.l 0) (.l 36)))) (.n4 12 15 18 (.n2 11 (.l 0) (.l 0)) (.n2 13 (.l 18) (.n2 14 (.l 0) (.l 0))) (.n2 16 (.l 0) (.n2 17 (.l 0) (.l 18))) (.n2 19 (.l 0) (.n2 20 (.l 36) (.l 0)))) (.n4 23 26 28 (.n2 22 (.l 36) (.l 0)) (.n2 24 (.l 0) (.n2 25 (.l 18) (.l 0))) (.n2 27 (.l 0) (.l 0)) (.n2 29 (.l 0) (.n2 30 (.l 0) (.l 0)))) (.n4 33 36 39 (.n2 32 (.l 18) (.l 0)) (.n2 34 (.l 0) (.n2 35 (.l 9) (.l 0))) (.n2 37 (.l 1) (.n2 38 (.l 9) (.l 9))) (.n2 40 (.l 18) (.n2 41 (.l 3) (.l 6)))))
def redFiberTree4 : QTreeNat := (.n4 10 21 31 (.n4 2 5 7 (.n2 1 (.l 0) (.l 0)) (.n2 3 (.l 0) (.n2 4 (.l 0) (.l 2))) (.n2 6 (.l 0) (.l 0)) (.n2 8 (.l 0) (.n2 9 (.l 0) (.l 0)))) (.n4 12 15 18 (.n2 11 (.l 0) (.l 0)) (.n2 13 (.l 0) (.n2 14 (.l 0) (.l 0))) (.n2 16 (.l 0) (.n2 17 (.l 24) (.l 0))) (.n2 19 (.l 24) (.n2 20 (.l 0) (.l 0)))) (.n4 23 26 28 (.n2 22 (.l 0) (.l 24)) (.n2 24 (.l 0) (.n2 25 (.l 0) (.l 12))) (.n2 27 (.l 0) (.l 0)) (.n2 29 (.l 12) (.n2 30 (.l 0) (.l 12)))) (.n4 33 36 39 (.n2 32 (.l 0) (.l 24)) (.n2 34 (.l 0) (.n2 35 (.l 0) (.l 12))) (.n2 37 (.l 0) (.n2 38 (.l 6) (.l 0))) (.n2 40 (.l 12) (.n2 41 (.l 2) (.l 4)))))

def redFiberTab (k : Fin 5) (r : Fin 42) : Int :=
  Int.ofNat (match k.val with
    | 0 => redFiberTree0.get r.val
    | 1 => redFiberTree1.get r.val
    | 2 => redFiberTree2.get r.val
    | 3 => redFiberTree3.get r.val
    | _ => redFiberTree4.get r.val)

def redFiberList (k : Fin 5) : List Int := (List.finRange 42).map (redFiberTab k)

def allowedClassOrbPred1 (z : Fin 720) : Bool :=
  let cz := classOrbRaw z
  let pz := ofFin6 z
  (Nat.blt cz 42 == s6Allowed z) &&
  (classOrbRawTree.get (toFin6FastRaw pz.inv) == cz) &&
  (classOrbRawTree.get (toFin6FastRaw ((ofFin6 genS).conj pz)) == cz) &&
  (classOrbRawTree.get (toFin6FastRaw ((ofFin6 genC).conj pz)) == cz) &&
  ((cz == 0) == (z.val == 0)) &&
  (Nat.blt cz 5 || (cz == 42))

set_option maxRecDepth 4000 in set_option maxHeartbeats 15000000 in theorem allowed_c1_s0 : allFinSlice 720 allowedClassOrbPred1 0 180 (by omega) = true := by decide
set_option maxRecDepth 4000 in set_option maxHeartbeats 15000000 in theorem allowed_c1_s1 : allFinSlice 720 allowedClassOrbPred1 180 180 (by omega) = true := by decide
set_option maxRecDepth 4000 in set_option maxHeartbeats 15000000 in theorem allowed_c1_s2 : allFinSlice 720 allowedClassOrbPred1 360 180 (by omega) = true := by decide
set_option maxRecDepth 4000 in set_option maxHeartbeats 15000000 in theorem allowed_c1_s3 : allFinSlice 720 allowedClassOrbPred1 540 180 (by omega) = true := by decide

theorem allowed_classOrb_check1 :
    s6Allowed s6Group.e = true ∧
    s6ClassOrb s6Group.e = some ⟨0, by omega⟩ ∧
    allFinFast 720 (fun z =>
      let cz := classOrbRaw z
      let pz := ofFin6 z
      (Nat.blt cz 42 == s6Allowed z) &&
      (classOrbRawTree.get (toFin6FastRaw pz.inv) == cz) &&
      (classOrbRawTree.get (toFin6FastRaw ((ofFin6 genS).conj pz)) == cz) &&
      (classOrbRawTree.get (toFin6FastRaw ((ofFin6 genC).conj pz)) == cz) &&
      ((cz == 0) == (z.val == 0)) &&
      (Nat.blt cz 5 || (cz == 42))) 720 (Nat.le_refl 720) = true :=
  ⟨by decide, by decide, allFinFast_720_of_slices4 allowed_c1_s0 allowed_c1_s1 allowed_c1_s2 allowed_c1_s3⟩

def allowedClassOrbPred2 (z : Fin 720) : Bool :=
  let cz := classOrbRaw z
  if Nat.blt cz 42 then
    Nat.blt cz 5 && ((ofFin6 (conjToClassRep z)).conj (ofFin6 z)).beq (ofFin6 (fin720 (s6ClsRepTree.get cz)))
  else true

set_option maxRecDepth 4000 in set_option maxHeartbeats 15000000 in theorem allowed_c2_s0 : allFinSlice 720 allowedClassOrbPred2 0 180 (by omega) = true := by decide
set_option maxRecDepth 4000 in set_option maxHeartbeats 15000000 in theorem allowed_c2_s1 : allFinSlice 720 allowedClassOrbPred2 180 180 (by omega) = true := by decide
set_option maxRecDepth 4000 in set_option maxHeartbeats 15000000 in theorem allowed_c2_s2 : allFinSlice 720 allowedClassOrbPred2 360 180 (by omega) = true := by decide
set_option maxRecDepth 4000 in set_option maxHeartbeats 15000000 in theorem allowed_c2_s3 : allFinSlice 720 allowedClassOrbPred2 540 180 (by omega) = true := by decide
set_option maxRecDepth 4000 in set_option maxHeartbeats 15000000 in theorem allowed_c2_hist : histFin720 classOrbRaw = redFiberList ⟨0, by omega⟩ := by decide
set_option maxRecDepth 4000 in set_option maxHeartbeats 15000000 in theorem allowed_c2_sz : allFinFast 42 (fun r => redFiberTree0.get r.val == s6ClsSizeTree.get r.val) 42 (Nat.le_refl 42) = true := by decide

theorem allowed_classOrb_check2 :
    allFinFast 720 (fun z =>
      let cz := classOrbRaw z
      if Nat.blt cz 42 then
        Nat.blt cz 5 && ((ofFin6 (conjToClassRep z)).conj (ofFin6 z)).beq (ofFin6 (fin720 (s6ClsRepTree.get cz)))
      else true) 720 (Nat.le_refl 720) = true ∧
    histFin720 classOrbRaw = redFiberList ⟨0, by omega⟩ ∧
    allFinFast 42 (fun r => redFiberTree0.get r.val == s6ClsSizeTree.get r.val) 42 (Nat.le_refl 42) = true :=
  ⟨allFinFast_720_of_slices4 allowed_c2_s0 allowed_c2_s1 allowed_c2_s2 allowed_c2_s3, allowed_c2_hist, allowed_c2_sz⟩

theorem s6Allowed_e : s6Allowed s6Group.e = true := allowed_classOrb_check1.1
theorem s6ClassOrb_e : s6ClassOrb s6Group.e = some ⟨0, by omega⟩ := allowed_classOrb_check1.2.1

theorem s6ClassOrb_some_iff (z : Fin 720) : (s6ClassOrb z).isSome = s6Allowed z := by
  have h := allFinFast_true allowed_classOrb_check1.2.2 z
  simp only [Bool.and_eq_true] at h
  have h1 := beq_iff_eq.mp h.1.1.1.1.1
  unfold s6ClassOrb optFin42; by_cases hlt : classOrbRaw z < 42
  · have hb : Nat.blt (classOrbRaw z) 42 = true := Nat.blt_eq.mpr hlt
    simp only [hlt, ↓reduceDIte]; rw [← h1, hb]; rfl
  · have hb : Nat.blt (classOrbRaw z) 42 = false := Bool.eq_false_iff.mpr (fun ht => hlt (Nat.blt_eq.mp ht))
    simp only [hlt, ↓reduceDIte]; rw [← h1, hb]; rfl

theorem s6ClassOrb_inv (z : Fin 720) : s6ClassOrb (s6Group.inv z) = s6ClassOrb z := by
  have h := allFinFast_true allowed_classOrb_check1.2.2 z
  simp only [Bool.and_eq_true] at h
  have hinv : classOrbRawTree.get (toFin6FastRaw (ofFin6 z).inv) = classOrbRaw z := beq_iff_eq.mp h.1.1.1.1.2
  unfold s6ClassOrb classOrbRaw; rw [s6Inv_val_eq_fastRaw, hinv]; rfl

theorem s6ClassOrb_conj : ∀ g z : Fin 720, s6ClassOrb (s6Group.conj g z) = s6ClassOrb z :=
  s6_conj_inv_of_gens s6ClassOrb
    (fun z => by
      have h := allFinFast_true allowed_classOrb_check1.2.2 z; simp only [Bool.and_eq_true] at h
      unfold s6ClassOrb classOrbRaw; rw [s6Conj_val_eq_fastRaw, beq_iff_eq.mp h.1.1.1.2]; rfl)
    (fun z => by
      have h := allFinFast_true allowed_classOrb_check1.2.2 z; simp only [Bool.and_eq_true] at h
      unfold s6ClassOrb classOrbRaw; rw [s6Conj_val_eq_fastRaw, beq_iff_eq.mp h.1.1.2]; rfl)

theorem s6Allowed_inv (z : Fin 720) : s6Allowed (s6Group.inv z) = s6Allowed z := by
  rw [← s6ClassOrb_some_iff, ← s6ClassOrb_some_iff, s6ClassOrb_inv]
theorem s6Allowed_conj (g z : Fin 720) : s6Allowed (s6Group.conj g z) = s6Allowed z := by
  rw [← s6ClassOrb_some_iff, ← s6ClassOrb_some_iff, s6ClassOrb_conj]

theorem optFin42_beq_iff (n : Nat) (r : Fin 42) : (optFin42 n == some r) = (n == r.val) := by
  unfold optFin42; by_cases h : n < 42
  · simp only [h, ↓reduceDIte]; apply Bool.eq_iff_iff.mpr; rw [beq_iff_eq, beq_iff_eq]
    exact ⟨fun he => congrArg Fin.val (Option.some.inj he), fun he => congrArg some (Fin.ext he)⟩
  · simp only [h, ↓reduceDIte]; simp [beq_false_of_ne (by omega : n ≠ r.val)]

theorem s6ClassOrb_eq_zero_iff (z : Fin 720) : s6ClassOrb z = some ⟨0, by omega⟩ ↔ z = s6Group.e := by
  have h := allFinFast_true allowed_classOrb_check1.2.2 z; simp only [Bool.and_eq_true] at h
  have heq := beq_iff_eq.mp h.1.2
  rw [← beq_iff_eq]; unfold s6ClassOrb; rw [optFin42_beq_iff]
  change (classOrbRaw z == 0) = true ↔ z = ⟨0, by omega⟩
  rw [heq, beq_iff_eq]; exact ⟨fun hv => Fin.ext hv, fun hf => congrArg Fin.val hf⟩

theorem s6ClassOrb_lt5_and_rep (z : Fin 720) (r : Fin 42) (h : s6ClassOrb z = some r) :
    r.val < 5 ∧ s6Group.conj (conjToClassRep z) z = s6ClsRep r := by
  have hraw : classOrbRaw z = r.val := beq_iff_eq.mp (by rw [← optFin42_beq_iff, ← h]; exact beq_self_eq_true _)
  have hck := allFinFast_true allowed_classOrb_check2.1 z
  have hblt : Nat.blt (classOrbRaw z) 42 = true := Nat.blt_eq.mpr (by omega)
  simp only [hblt, ↓reduceIte, Bool.and_eq_true] at hck
  refine ⟨by have := Nat.blt_eq.mp hck.1; omega, ?_⟩
  have hp := (Perm6.beq_iff_eq _ _).mp hck.2
  rw [hraw] at hp
  exact ofFin6_inj _ _ ((ofFin6_s6Conj _ _).trans hp)

theorem s6ClassOrb_transitive (r : Fin 42) (z : Fin 720) (h : s6ClassOrb z = some r) :
    ∃ g : Fin 720, s6Group.conj g z = s6ClsRep r :=
  ⟨conjToClassRep z, (s6ClassOrb_lt5_and_rep z r h).2⟩

theorem getBucket_map_finRange {n : Nat} (f : Fin n → Int) (r : Fin n) :
    getBucket r.val ((List.finRange n).map f) = f r := by
  have haux : ∀ (L : List (Fin n)) (i : Nat) (hi : i < L.length),
      getBucket i (L.map f) = f L[i] := by
    intro L; induction L with
    | nil => intro i hi; simp at hi
    | cons x xs ih =>
      intro i hi; cases i with
      | zero => rfl
      | succ i' =>
        simp [List.map_cons, getBucket]
        exact ih i' (by simp at hi; omega)
  have hlen : r.val < (List.finRange n).length := by simp [r.isLt]
  rw [haux (List.finRange n) r.val hlen]
  simp

theorem getBucket_redFiberList (k : Fin 5) (r : Fin 42) : getBucket r.val (redFiberList k) = redFiberTab k r :=
  getBucket_map_finRange (redFiberTab k) r

theorem s6ClsSize_eq (r : Fin 42) :
    sumInt (fun z : Fin 720 => if s6ClassOrb z == some r then 1 else 0) = s6ClsSize r := by
  have hrew : ∀ z : Fin 720, (if s6ClassOrb z == some r then (1 : Int) else 0) = (if classOrbRaw z == r.val then 1 else 0) :=
    fun z => by unfold s6ClassOrb; rw [optFin42_beq_iff]
  rw [sumInt_congr hrew, ← getBucket_histFin720, allowed_classOrb_check2.2.1, getBucket_redFiberList]
  unfold redFiberTab s6ClsSize; dsimp only
  exact congrArg Int.ofNat (beq_iff_eq.mp (allFinFast_true allowed_classOrb_check2.2.2 r))

-- Centralizer reduction (100% pure-Bool check!)
def centGen0 (k : Fin 5) : Fin 720 := match k.val with | 1 => fin720 33 | 2 => fin720 9 | 3 => fin720 3 | 4 => fin720 153 | _ => fin720 0
def centGen1 (k : Fin 5) : Fin 720 := match k.val with | 1 => fin720 33 | 2 => fin720 120 | 3 => fin720 450 | 4 => fin720 153 | _ => fin720 0

def evalCentCode (k : Fin 5) : Nat → Nat → Fin 720
  | 0, _ => s6Group.e
  | fuel + 1, c =>
    if Nat.ble c 1 then s6Group.e
    else if c % 2 == 0 then s6Group.mul (centGen0 k) (evalCentCode k fuel (c / 2))
    else s6Group.mul (centGen1 k) (evalCentCode k fuel (c / 2))

def evalCentCodePerm (k : Fin 5) : Nat → Nat → Perm6
  | 0, _ => Perm6.id
  | fuel + 1, c =>
    if Nat.ble c 1 then Perm6.id
    else if c % 2 == 0 then (ofFin6 (centGen0 k)).mul (evalCentCodePerm k fuel (c / 2))
    else (ofFin6 (centGen1 k)).mul (evalCentCodePerm k fuel (c / 2))

theorem ofFin6_evalCentCode (k : Fin 5) : ∀ (fuel c : Nat), ofFin6 (evalCentCode k fuel c) = evalCentCodePerm k fuel c
  | 0, _ => ofFin6_zero
  | fuel + 1, c => by
    unfold evalCentCode evalCentCodePerm
    by_cases h1 : Nat.ble c 1 = true
    · simp only [h1, ↓reduceIte]; exact ofFin6_zero
    · simp only [h1, Bool.false_eq_true, ↓reduceIte]
      by_cases h2 : (c % 2 == 0) = true
      · simp only [h2, ↓reduceIte]; rw [ofFin6_s6Group_mul, ofFin6_evalCentCode k fuel]
      · simp only [h2, Bool.false_eq_true, ↓reduceIte]; rw [ofFin6_s6Group_mul, ofFin6_evalCentCode k fuel]

def centWordList1 : List (Nat × Nat) := [(0, 1), (33, 2), (64, 4), (90, 8), (96, 16)]
def centWordList2 : List (Nat × Nat) := [(0, 1), (9, 2), (16, 4), (18, 8), (120, 3), (129, 5), (136, 9), (138, 17)]
def centWordList3 : List (Nat × Nat) := [(0, 1), (3, 2), (4, 4), (144, 13), (147, 21), (148, 37), (240, 25), (243, 41), (244, 73), (450, 3), (453, 5), (454, 9), (594, 6), (597, 10), (598, 18), (690, 12), (693, 20), (694, 36)]
def centWordList4 : List (Nat × Nat) := [(0, 1), (153, 2), (304, 4), (450, 8), (576, 16), (600, 32)]

def centWordCode (k : Fin 5) (c : Fin 720) : Nat :=
  match k.val with
  | 1 => lookupAssocNat centWordList1 c.val
  | 2 => lookupAssocNat centWordList2 c.val
  | 3 => lookupAssocNat centWordList3 c.val
  | 4 => lookupAssocNat centWordList4 c.val
  | _ => 1

def checkCentK (k : Fin 5) : Bool :=
  let ckP := ofFin6 (s6ClsRep ⟨k.val, by omega⟩)
  let g0P := ofFin6 (centGen0 k)
  let g1P := ofFin6 (centGen1 k)
  allFinFast 720 (fun c =>
    let pc := ofFin6 c
    if (pc.conj ckP).beq ckP then (evalCentCodePerm k 16 (centWordCode k c)).beq pc else true) 720 (Nat.le_refl 720) &&
  allFinFast 720 (fun y =>
    let py := ofFin6 y; let ry := redPairOrbRawNat k.val y.val
    (redPairOrbRawNat k.val (toFin6FastRaw (g0P.conj py)) == ry) &&
    (redPairOrbRawNat k.val (toFin6FastRaw (g1P.conj py)) == ry)) 720 (Nat.le_refl 720)

def checkCentK1Slice (k : Fin 5) (lo cnt : Nat) (hk : lo + cnt ≤ 720) : Bool :=
  let ckP := ofFin6 (s6ClsRep ⟨k.val, by omega⟩)
  allFinSlice 720 (fun c =>
    let pc := ofFin6 c
    if (pc.conj ckP).beq ckP then (evalCentCodePerm k 16 (centWordCode k c)).beq pc else true) lo cnt hk

def checkCentK2Slice (k : Fin 5) (lo cnt : Nat) (hk : lo + cnt ≤ 720) : Bool :=
  let g0P := ofFin6 (centGen0 k)
  let g1P := ofFin6 (centGen1 k)
  allFinSlice 720 (fun y =>
    let py := ofFin6 y; let ry := redPairOrbRawNat k.val y.val
    (redPairOrbRawNat k.val (toFin6FastRaw (g0P.conj py)) == ry) &&
    (redPairOrbRawNat k.val (toFin6FastRaw (g1P.conj py)) == ry)) lo cnt hk

set_option maxRecDepth 4000 in set_option maxHeartbeats 15000000 in theorem cent_k1_p1_s0 : checkCentK1Slice ⟨1, by omega⟩ 0 180 (by omega) = true := by decide
set_option maxRecDepth 4000 in set_option maxHeartbeats 15000000 in theorem cent_k1_p1_s1 : checkCentK1Slice ⟨1, by omega⟩ 180 180 (by omega) = true := by decide
set_option maxRecDepth 4000 in set_option maxHeartbeats 15000000 in theorem cent_k1_p1_s2 : checkCentK1Slice ⟨1, by omega⟩ 360 180 (by omega) = true := by decide
set_option maxRecDepth 4000 in set_option maxHeartbeats 15000000 in theorem cent_k1_p1_s3 : checkCentK1Slice ⟨1, by omega⟩ 540 180 (by omega) = true := by decide
set_option maxRecDepth 4000 in set_option maxHeartbeats 15000000 in theorem cent_k1_p2_s0 : checkCentK2Slice ⟨1, by omega⟩ 0 180 (by omega) = true := by decide
set_option maxRecDepth 4000 in set_option maxHeartbeats 15000000 in theorem cent_k1_p2_s1 : checkCentK2Slice ⟨1, by omega⟩ 180 180 (by omega) = true := by decide
set_option maxRecDepth 4000 in set_option maxHeartbeats 15000000 in theorem cent_k1_p2_s2 : checkCentK2Slice ⟨1, by omega⟩ 360 180 (by omega) = true := by decide
set_option maxRecDepth 4000 in set_option maxHeartbeats 15000000 in theorem cent_k1_p2_s3 : checkCentK2Slice ⟨1, by omega⟩ 540 180 (by omega) = true := by decide
theorem cent_k1 : checkCentK ⟨1, by omega⟩ = true := by
  unfold checkCentK
  exact Bool.and_eq_true_iff.mpr ⟨allFinFast_720_of_slices4 cent_k1_p1_s0 cent_k1_p1_s1 cent_k1_p1_s2 cent_k1_p1_s3, allFinFast_720_of_slices4 cent_k1_p2_s0 cent_k1_p2_s1 cent_k1_p2_s2 cent_k1_p2_s3⟩
set_option maxRecDepth 4000 in set_option maxHeartbeats 15000000 in theorem cent_k2_p1_s0 : checkCentK1Slice ⟨2, by omega⟩ 0 180 (by omega) = true := by decide
set_option maxRecDepth 4000 in set_option maxHeartbeats 15000000 in theorem cent_k2_p1_s1 : checkCentK1Slice ⟨2, by omega⟩ 180 180 (by omega) = true := by decide
set_option maxRecDepth 4000 in set_option maxHeartbeats 15000000 in theorem cent_k2_p1_s2 : checkCentK1Slice ⟨2, by omega⟩ 360 180 (by omega) = true := by decide
set_option maxRecDepth 4000 in set_option maxHeartbeats 15000000 in theorem cent_k2_p1_s3 : checkCentK1Slice ⟨2, by omega⟩ 540 180 (by omega) = true := by decide
set_option maxRecDepth 4000 in set_option maxHeartbeats 15000000 in theorem cent_k2_p2_s0 : checkCentK2Slice ⟨2, by omega⟩ 0 180 (by omega) = true := by decide
set_option maxRecDepth 4000 in set_option maxHeartbeats 15000000 in theorem cent_k2_p2_s1 : checkCentK2Slice ⟨2, by omega⟩ 180 180 (by omega) = true := by decide
set_option maxRecDepth 4000 in set_option maxHeartbeats 15000000 in theorem cent_k2_p2_s2 : checkCentK2Slice ⟨2, by omega⟩ 360 180 (by omega) = true := by decide
set_option maxRecDepth 4000 in set_option maxHeartbeats 15000000 in theorem cent_k2_p2_s3 : checkCentK2Slice ⟨2, by omega⟩ 540 180 (by omega) = true := by decide
theorem cent_k2 : checkCentK ⟨2, by omega⟩ = true := by
  unfold checkCentK
  exact Bool.and_eq_true_iff.mpr ⟨allFinFast_720_of_slices4 cent_k2_p1_s0 cent_k2_p1_s1 cent_k2_p1_s2 cent_k2_p1_s3, allFinFast_720_of_slices4 cent_k2_p2_s0 cent_k2_p2_s1 cent_k2_p2_s2 cent_k2_p2_s3⟩
set_option maxRecDepth 4000 in set_option maxHeartbeats 15000000 in theorem cent_k3_p1_s0 : checkCentK1Slice ⟨3, by omega⟩ 0 180 (by omega) = true := by decide
set_option maxRecDepth 4000 in set_option maxHeartbeats 15000000 in theorem cent_k3_p1_s1 : checkCentK1Slice ⟨3, by omega⟩ 180 180 (by omega) = true := by decide
set_option maxRecDepth 4000 in set_option maxHeartbeats 15000000 in theorem cent_k3_p1_s2 : checkCentK1Slice ⟨3, by omega⟩ 360 180 (by omega) = true := by decide
set_option maxRecDepth 4000 in set_option maxHeartbeats 15000000 in theorem cent_k3_p1_s3 : checkCentK1Slice ⟨3, by omega⟩ 540 180 (by omega) = true := by decide
set_option maxRecDepth 4000 in set_option maxHeartbeats 15000000 in theorem cent_k3_p2_s0 : checkCentK2Slice ⟨3, by omega⟩ 0 180 (by omega) = true := by decide
set_option maxRecDepth 4000 in set_option maxHeartbeats 15000000 in theorem cent_k3_p2_s1 : checkCentK2Slice ⟨3, by omega⟩ 180 180 (by omega) = true := by decide
set_option maxRecDepth 4000 in set_option maxHeartbeats 15000000 in theorem cent_k3_p2_s2 : checkCentK2Slice ⟨3, by omega⟩ 360 180 (by omega) = true := by decide
set_option maxRecDepth 4000 in set_option maxHeartbeats 15000000 in theorem cent_k3_p2_s3 : checkCentK2Slice ⟨3, by omega⟩ 540 180 (by omega) = true := by decide
theorem cent_k3 : checkCentK ⟨3, by omega⟩ = true := by
  unfold checkCentK
  exact Bool.and_eq_true_iff.mpr ⟨allFinFast_720_of_slices4 cent_k3_p1_s0 cent_k3_p1_s1 cent_k3_p1_s2 cent_k3_p1_s3, allFinFast_720_of_slices4 cent_k3_p2_s0 cent_k3_p2_s1 cent_k3_p2_s2 cent_k3_p2_s3⟩
set_option maxRecDepth 4000 in set_option maxHeartbeats 15000000 in theorem cent_k4_p1_s0 : checkCentK1Slice ⟨4, by omega⟩ 0 180 (by omega) = true := by decide
set_option maxRecDepth 4000 in set_option maxHeartbeats 15000000 in theorem cent_k4_p1_s1 : checkCentK1Slice ⟨4, by omega⟩ 180 180 (by omega) = true := by decide
set_option maxRecDepth 4000 in set_option maxHeartbeats 15000000 in theorem cent_k4_p1_s2 : checkCentK1Slice ⟨4, by omega⟩ 360 180 (by omega) = true := by decide
set_option maxRecDepth 4000 in set_option maxHeartbeats 15000000 in theorem cent_k4_p1_s3 : checkCentK1Slice ⟨4, by omega⟩ 540 180 (by omega) = true := by decide
set_option maxRecDepth 4000 in set_option maxHeartbeats 15000000 in theorem cent_k4_p2_s0 : checkCentK2Slice ⟨4, by omega⟩ 0 180 (by omega) = true := by decide
set_option maxRecDepth 4000 in set_option maxHeartbeats 15000000 in theorem cent_k4_p2_s1 : checkCentK2Slice ⟨4, by omega⟩ 180 180 (by omega) = true := by decide
set_option maxRecDepth 4000 in set_option maxHeartbeats 15000000 in theorem cent_k4_p2_s2 : checkCentK2Slice ⟨4, by omega⟩ 360 180 (by omega) = true := by decide
set_option maxRecDepth 4000 in set_option maxHeartbeats 15000000 in theorem cent_k4_p2_s3 : checkCentK2Slice ⟨4, by omega⟩ 540 180 (by omega) = true := by decide
theorem cent_k4 : checkCentK ⟨4, by omega⟩ = true := by
  unfold checkCentK
  exact Bool.and_eq_true_iff.mpr ⟨allFinFast_720_of_slices4 cent_k4_p1_s0 cent_k4_p1_s1 cent_k4_p1_s2 cent_k4_p1_s3, allFinFast_720_of_slices4 cent_k4_p2_s0 cent_k4_p2_s1 cent_k4_p2_s2 cent_k4_p2_s3⟩

theorem cent_k_all (k : Fin 5) (hk : k.val ≠ 0) : checkCentK k = true := by
  rcases k with ⟨kv, hkv⟩; match kv, hkv with
  | 0, _ => exact False.elim (hk rfl) | 1, _ => exact cent_k1 | 2, _ => exact cent_k2 | 3, _ => exact cent_k3 | 4, _ => exact cent_k4

theorem redPairOrb_cent_inv (k : Fin 5) (c y : Fin 720)
    (hc : s6Group.conj c (s6ClsRep ⟨k.val, by omega⟩) = s6ClsRep ⟨k.val, by omega⟩) :
    redPairOrb k (s6Group.conj c y) = redPairOrb k y := by
  by_cases hk0 : k.val = 0
  · have hke : k = ⟨0, by omega⟩ := Fin.ext hk0; rw [hke]; exact s6ClassOrb_conj c y
  · have hck := Bool.and_eq_true_iff.mp (cent_k_all k hk0)
    have hcm := allFinFast_true hck.1 c
    have hpc : ((ofFin6 c).conj (ofFin6 (s6ClsRep ⟨k.val, by omega⟩))).beq (ofFin6 (s6ClsRep ⟨k.val, by omega⟩)) = true :=
      (Perm6.beq_iff_eq _ _).mpr (by rw [← ofFin6_s6Conj, hc])
    dsimp only at hcm; rw [if_pos hpc] at hcm
    have hw : evalCentCode k 16 (centWordCode k c) = c :=
      ofFin6_inj _ _ ((ofFin6_evalCentCode k 16 _).trans ((Perm6.beq_iff_eq _ _).mp hcm))
    have haux : ∀ (fuel code : Nat) (z : Fin 720), redPairOrb k (s6Group.conj (evalCentCode k fuel code) z) = redPairOrb k z := by
      intro fuel; induction fuel with
      | zero => intro code z; simp only [evalCentCode, s6Group.conj_e_left]
      | succ f ih =>
        intro code z; unfold evalCentCode
        by_cases h1 : Nat.ble code 1 = true
        · simp only [h1, ↓reduceIte, s6Group.conj_e_left]
        · simp only [h1, Bool.false_eq_true, ↓reduceIte]
          by_cases h2 : (code % 2 == 0) = true
          · simp only [h2, ↓reduceIte]; rw [← s6Group.conj_conj]
            have h0 := beq_iff_eq.mp (Bool.and_eq_true_iff.mp (allFinFast_true hck.2 (s6Group.conj (evalCentCode k f (code / 2)) z))).1
            unfold redPairOrb redPairOrbRaw; rw [s6Conj_val_eq_fastRaw, h0]; exact ih (code / 2) z
          · simp only [h2, Bool.false_eq_true, ↓reduceIte]; rw [← s6Group.conj_conj]
            have h1' := beq_iff_eq.mp (Bool.and_eq_true_iff.mp (allFinFast_true hck.2 (s6Group.conj (evalCentCode k f (code / 2)) z))).2
            unfold redPairOrb redPairOrbRaw; rw [s6Conj_val_eq_fastRaw, h1']; exact ih (code / 2) z
    rw [← hw]; exact haux 16 (centWordCode k c) y

theorem s6PairOrb_conj (g z1 z2 : Fin 720) :
    s6PairOrb (s6Group.conj g z1) (s6Group.conj g z2) = s6PairOrb z1 z2 := by
  unfold s6PairOrb; rw [s6ClassOrb_conj g z1]
  cases hco : s6ClassOrb z1 with
  | none => rfl
  | some r1 =>
    have hr1 := s6ClassOrb_lt5_and_rep z1 r1 hco
    have hr2 := s6ClassOrb_lt5_and_rep (s6Group.conj g z1) r1 ((s6ClassOrb_conj g z1).trans hco)
    simp only [hr1.1, ↓reduceDIte]
    let h1 := conjToClassRep z1; let h2 := conjToClassRep (s6Group.conj g z1)
    let c := s6Group.mul (s6Group.mul h2 g) (s6Group.inv h1)
    have hcc : s6Group.conj c (s6ClsRep ⟨r1.val, by omega⟩) = s6ClsRep ⟨r1.val, by omega⟩ := by
      have hrep : s6ClsRep ⟨r1.val, by omega⟩ = s6ClsRep r1 := by congr 1
      rw [hrep]
      calc s6Group.conj c (s6ClsRep r1)
          = s6Group.conj h2 (s6Group.conj g (s6Group.conj (s6Group.inv h1) (s6ClsRep r1))) := by
              dsimp only [c]; rw [← s6Group.conj_conj, ← s6Group.conj_conj]
        _ = s6Group.conj h2 (s6Group.conj g z1) := by rw [← hr1.2, s6Group.conj_inv_left]
        _ = s6ClsRep r1 := hr2.2
    have hy : s6Group.conj h2 (s6Group.conj g z2) = s6Group.conj c (s6Group.conj h1 z2) := by
      dsimp only [c]; rw [← s6Group.conj_conj, s6Group.conj_inv_left, ← s6Group.conj_conj]
    rw [hy]; exact redPairOrb_cent_inv ⟨r1.val, hr1.1⟩ c (s6Group.conj h1 z2) hcc

theorem s6ClassOrb_clsRep_check :
    allFinFast 5 (fun k => classOrbRaw (s6ClsRep ⟨k.val, by omega⟩) == k.val) 5 (Nat.le_refl 5) = true := by decide

theorem s6PairOrb_at_clsRep (k : Fin 5) (y : Fin 720) :
    s6PairOrb (s6ClsRep ⟨k.val, by omega⟩) y = redPairOrb k y := by
  have hco_ck : s6ClassOrb (s6ClsRep ⟨k.val, by omega⟩) = some ⟨k.val, by omega⟩ :=
    beq_iff_eq.mp (by unfold s6ClassOrb; rw [optFin42_beq_iff]; exact allFinFast_true s6ClassOrb_clsRep_check k)
  unfold s6PairOrb; rw [hco_ck]; simp only [k.isLt, ↓reduceDIte]
  exact redPairOrb_cent_inv k (conjToClassRep (s6ClsRep ⟨k.val, by omega⟩)) y (s6ClassOrb_lt5_and_rep _ _ hco_ck).2

def checkRedPropsK (k : Fin 5) : Bool :=
  let ck := s6ClsRep ⟨k.val, by omega⟩
  let ckP := ofFin6 ck; let ckInv := s6Group.inv ck; let ckInvP := ckP.inv
  allFinFast 720 (fun y =>
    let yP := ofFin6 y
    let diffRaw := toFin6FastRaw (ckInvP.mul yP)
    let diff := fin720 diffRaw
    let orbRaw := redPairOrbRawNat k.val y.val
    let orbSome := Nat.blt orbRaw 42
    (orbSome == (Nat.blt (classOrbRaw y) 5 && Nat.blt (classOrbRawTree.get diffRaw) 5)) &&
    ((orbRaw == 0) == ((k.val == 0) && (y.val == 0))) &&
    (s6PairOrbRawFast y ck == orbRaw) &&
    (s6PairOrbRawFast ckInv diff == orbRaw) &&
    (if orbSome && !(orbRaw == 0) && !(s6ClsSizeTree.get orbRaw == 0) then
       ((ck.val == 0) && (classOrbRaw y == orbRaw)) ||
       ((y.val == 0) && (classOrbRaw ck == orbRaw)) ||
       ((ck.val == y.val) && (classOrbRaw ck == orbRaw))
     else true)) 720 (Nat.le_refl 720)

def checkRedPropsSlice (k : Fin 5) (lo cnt : Nat) (hk : lo + cnt ≤ 720) : Bool :=
  let ck := s6ClsRep ⟨k.val, by omega⟩
  let ckP := ofFin6 ck; let ckInv := s6Group.inv ck; let ckInvP := ckP.inv
  allFinSlice 720 (fun y =>
    let yP := ofFin6 y
    let diffRaw := toFin6FastRaw (ckInvP.mul yP)
    let diff := fin720 diffRaw
    let orbRaw := redPairOrbRawNat k.val y.val
    let orbSome := Nat.blt orbRaw 42
    (orbSome == (Nat.blt (classOrbRaw y) 5 && Nat.blt (classOrbRawTree.get diffRaw) 5)) &&
    ((orbRaw == 0) == ((k.val == 0) && (y.val == 0))) &&
    (s6PairOrbRawFast y ck == orbRaw) &&
    (s6PairOrbRawFast ckInv diff == orbRaw) &&
    (if orbSome && !(orbRaw == 0) && !(s6ClsSizeTree.get orbRaw == 0) then
       ((ck.val == 0) && (classOrbRaw y == orbRaw)) ||
       ((y.val == 0) && (classOrbRaw ck == orbRaw)) ||
       ((ck.val == y.val) && (classOrbRaw ck == orbRaw))
     else true)) lo cnt hk

set_option maxRecDepth 4000 in set_option maxHeartbeats 15000000 in theorem redProps_k0_s0 : checkRedPropsSlice ⟨0, by omega⟩ 0 90 (by omega) = true := by decide
set_option maxRecDepth 4000 in set_option maxHeartbeats 15000000 in theorem redProps_k0_s1 : checkRedPropsSlice ⟨0, by omega⟩ 90 90 (by omega) = true := by decide
set_option maxRecDepth 4000 in set_option maxHeartbeats 15000000 in theorem redProps_k0_s2 : checkRedPropsSlice ⟨0, by omega⟩ 180 90 (by omega) = true := by decide
set_option maxRecDepth 4000 in set_option maxHeartbeats 15000000 in theorem redProps_k0_s3 : checkRedPropsSlice ⟨0, by omega⟩ 270 90 (by omega) = true := by decide
set_option maxRecDepth 4000 in set_option maxHeartbeats 15000000 in theorem redProps_k0_s4 : checkRedPropsSlice ⟨0, by omega⟩ 360 90 (by omega) = true := by decide
set_option maxRecDepth 4000 in set_option maxHeartbeats 15000000 in theorem redProps_k0_s5 : checkRedPropsSlice ⟨0, by omega⟩ 450 90 (by omega) = true := by decide
set_option maxRecDepth 4000 in set_option maxHeartbeats 15000000 in theorem redProps_k0_s6 : checkRedPropsSlice ⟨0, by omega⟩ 540 90 (by omega) = true := by decide
set_option maxRecDepth 4000 in set_option maxHeartbeats 15000000 in theorem redProps_k0_s7 : checkRedPropsSlice ⟨0, by omega⟩ 630 90 (by omega) = true := by decide
theorem redProps_k0 : checkRedPropsK ⟨0, by omega⟩ = true := by unfold checkRedPropsK; exact allFinFast_720_of_slices8 redProps_k0_s0 redProps_k0_s1 redProps_k0_s2 redProps_k0_s3 redProps_k0_s4 redProps_k0_s5 redProps_k0_s6 redProps_k0_s7
set_option maxRecDepth 4000 in set_option maxHeartbeats 15000000 in theorem redProps_k1_s0 : checkRedPropsSlice ⟨1, by omega⟩ 0 90 (by omega) = true := by decide
set_option maxRecDepth 4000 in set_option maxHeartbeats 15000000 in theorem redProps_k1_s1 : checkRedPropsSlice ⟨1, by omega⟩ 90 90 (by omega) = true := by decide
set_option maxRecDepth 4000 in set_option maxHeartbeats 15000000 in theorem redProps_k1_s2 : checkRedPropsSlice ⟨1, by omega⟩ 180 90 (by omega) = true := by decide
set_option maxRecDepth 4000 in set_option maxHeartbeats 15000000 in theorem redProps_k1_s3 : checkRedPropsSlice ⟨1, by omega⟩ 270 90 (by omega) = true := by decide
set_option maxRecDepth 4000 in set_option maxHeartbeats 15000000 in theorem redProps_k1_s4 : checkRedPropsSlice ⟨1, by omega⟩ 360 90 (by omega) = true := by decide
set_option maxRecDepth 4000 in set_option maxHeartbeats 15000000 in theorem redProps_k1_s5 : checkRedPropsSlice ⟨1, by omega⟩ 450 90 (by omega) = true := by decide
set_option maxRecDepth 4000 in set_option maxHeartbeats 15000000 in theorem redProps_k1_s6 : checkRedPropsSlice ⟨1, by omega⟩ 540 90 (by omega) = true := by decide
set_option maxRecDepth 4000 in set_option maxHeartbeats 15000000 in theorem redProps_k1_s7 : checkRedPropsSlice ⟨1, by omega⟩ 630 90 (by omega) = true := by decide
theorem redProps_k1 : checkRedPropsK ⟨1, by omega⟩ = true := by unfold checkRedPropsK; exact allFinFast_720_of_slices8 redProps_k1_s0 redProps_k1_s1 redProps_k1_s2 redProps_k1_s3 redProps_k1_s4 redProps_k1_s5 redProps_k1_s6 redProps_k1_s7
set_option maxRecDepth 4000 in set_option maxHeartbeats 15000000 in theorem redProps_k2_s0 : checkRedPropsSlice ⟨2, by omega⟩ 0 90 (by omega) = true := by decide
set_option maxRecDepth 4000 in set_option maxHeartbeats 15000000 in theorem redProps_k2_s1 : checkRedPropsSlice ⟨2, by omega⟩ 90 90 (by omega) = true := by decide
set_option maxRecDepth 4000 in set_option maxHeartbeats 15000000 in theorem redProps_k2_s2 : checkRedPropsSlice ⟨2, by omega⟩ 180 90 (by omega) = true := by decide
set_option maxRecDepth 4000 in set_option maxHeartbeats 15000000 in theorem redProps_k2_s3 : checkRedPropsSlice ⟨2, by omega⟩ 270 90 (by omega) = true := by decide
set_option maxRecDepth 4000 in set_option maxHeartbeats 15000000 in theorem redProps_k2_s4 : checkRedPropsSlice ⟨2, by omega⟩ 360 90 (by omega) = true := by decide
set_option maxRecDepth 4000 in set_option maxHeartbeats 15000000 in theorem redProps_k2_s5 : checkRedPropsSlice ⟨2, by omega⟩ 450 90 (by omega) = true := by decide
set_option maxRecDepth 4000 in set_option maxHeartbeats 15000000 in theorem redProps_k2_s6 : checkRedPropsSlice ⟨2, by omega⟩ 540 90 (by omega) = true := by decide
set_option maxRecDepth 4000 in set_option maxHeartbeats 15000000 in theorem redProps_k2_s7 : checkRedPropsSlice ⟨2, by omega⟩ 630 90 (by omega) = true := by decide
theorem redProps_k2 : checkRedPropsK ⟨2, by omega⟩ = true := by unfold checkRedPropsK; exact allFinFast_720_of_slices8 redProps_k2_s0 redProps_k2_s1 redProps_k2_s2 redProps_k2_s3 redProps_k2_s4 redProps_k2_s5 redProps_k2_s6 redProps_k2_s7
set_option maxRecDepth 4000 in set_option maxHeartbeats 15000000 in theorem redProps_k3_s0 : checkRedPropsSlice ⟨3, by omega⟩ 0 90 (by omega) = true := by decide
set_option maxRecDepth 4000 in set_option maxHeartbeats 15000000 in theorem redProps_k3_s1 : checkRedPropsSlice ⟨3, by omega⟩ 90 90 (by omega) = true := by decide
set_option maxRecDepth 4000 in set_option maxHeartbeats 15000000 in theorem redProps_k3_s2 : checkRedPropsSlice ⟨3, by omega⟩ 180 90 (by omega) = true := by decide
set_option maxRecDepth 4000 in set_option maxHeartbeats 15000000 in theorem redProps_k3_s3 : checkRedPropsSlice ⟨3, by omega⟩ 270 90 (by omega) = true := by decide
set_option maxRecDepth 4000 in set_option maxHeartbeats 15000000 in theorem redProps_k3_s4 : checkRedPropsSlice ⟨3, by omega⟩ 360 90 (by omega) = true := by decide
set_option maxRecDepth 4000 in set_option maxHeartbeats 15000000 in theorem redProps_k3_s5 : checkRedPropsSlice ⟨3, by omega⟩ 450 90 (by omega) = true := by decide
set_option maxRecDepth 4000 in set_option maxHeartbeats 15000000 in theorem redProps_k3_s6 : checkRedPropsSlice ⟨3, by omega⟩ 540 90 (by omega) = true := by decide
set_option maxRecDepth 4000 in set_option maxHeartbeats 15000000 in theorem redProps_k3_s7 : checkRedPropsSlice ⟨3, by omega⟩ 630 90 (by omega) = true := by decide
theorem redProps_k3 : checkRedPropsK ⟨3, by omega⟩ = true := by unfold checkRedPropsK; exact allFinFast_720_of_slices8 redProps_k3_s0 redProps_k3_s1 redProps_k3_s2 redProps_k3_s3 redProps_k3_s4 redProps_k3_s5 redProps_k3_s6 redProps_k3_s7
set_option maxRecDepth 4000 in set_option maxHeartbeats 15000000 in theorem redProps_k4_s0 : checkRedPropsSlice ⟨4, by omega⟩ 0 90 (by omega) = true := by decide
set_option maxRecDepth 4000 in set_option maxHeartbeats 15000000 in theorem redProps_k4_s1 : checkRedPropsSlice ⟨4, by omega⟩ 90 90 (by omega) = true := by decide
set_option maxRecDepth 4000 in set_option maxHeartbeats 15000000 in theorem redProps_k4_s2 : checkRedPropsSlice ⟨4, by omega⟩ 180 90 (by omega) = true := by decide
set_option maxRecDepth 4000 in set_option maxHeartbeats 15000000 in theorem redProps_k4_s3 : checkRedPropsSlice ⟨4, by omega⟩ 270 90 (by omega) = true := by decide
set_option maxRecDepth 4000 in set_option maxHeartbeats 15000000 in theorem redProps_k4_s4 : checkRedPropsSlice ⟨4, by omega⟩ 360 90 (by omega) = true := by decide
set_option maxRecDepth 4000 in set_option maxHeartbeats 15000000 in theorem redProps_k4_s5 : checkRedPropsSlice ⟨4, by omega⟩ 450 90 (by omega) = true := by decide
set_option maxRecDepth 4000 in set_option maxHeartbeats 15000000 in theorem redProps_k4_s6 : checkRedPropsSlice ⟨4, by omega⟩ 540 90 (by omega) = true := by decide
set_option maxRecDepth 4000 in set_option maxHeartbeats 15000000 in theorem redProps_k4_s7 : checkRedPropsSlice ⟨4, by omega⟩ 630 90 (by omega) = true := by decide
theorem redProps_k4 : checkRedPropsK ⟨4, by omega⟩ = true := by unfold checkRedPropsK; exact allFinFast_720_of_slices8 redProps_k4_s0 redProps_k4_s1 redProps_k4_s2 redProps_k4_s3 redProps_k4_s4 redProps_k4_s5 redProps_k4_s6 redProps_k4_s7

theorem redProps_all (k : Fin 5) : checkRedPropsK k = true := by
  rcases k with ⟨kv, hkv⟩; match kv, hkv with
  | 0, _ => exact redProps_k0 | 1, _ => exact redProps_k1 | 2, _ => exact redProps_k2 | 3, _ => exact redProps_k3 | 4, _ => exact redProps_k4

theorem s6Allowed_eq_blt5 (z : Fin 720) : s6Allowed z = Nat.blt (classOrbRaw z) 5 := by
  have h := allFinFast_true allowed_classOrb_check1.2.2 z; simp only [Bool.and_eq_true, Bool.or_eq_true] at h
  rw [← beq_iff_eq.mp h.1.1.1.1.1]
  rcases h.2 with h5 | h42
  · have hlt : classOrbRaw z < 5 := Nat.blt_eq.mp h5
    rw [h5, Nat.blt_eq.mpr (by omega : classOrbRaw z < 42)]
  · have heq : classOrbRaw z = 42 := beq_iff_eq.mp h42
    rw [heq]; rfl

theorem fin720_eq_mul_inv (a b : Fin 720) :
    fin720 (toFin6FastRaw ((ofFin6 a).inv.mul (ofFin6 b))) = s6Group.mul (s6Group.inv a) b := by
  have hv := s6Mul_inv_val_eq_fastRaw a b
  apply Fin.ext; unfold fin720; dsimp only; rw [← hv]; exact Nat.mod_eq_of_lt (s6Group.mul (s6Group.inv a) b).isLt

theorem optFin42_isSome_eq_blt (n : Nat) : (optFin42 n).isSome = Nat.blt n 42 := by
  unfold optFin42; by_cases h : n < 42
  · simp [h, Nat.blt_eq.mpr h]
  · have hf : Nat.blt n 42 = false := Bool.eq_false_iff.mpr (fun ht => h (Nat.blt_eq.mp ht))
    simp [h, hf]

theorem s6PairOrb_some_iff (z1 z2 : Fin 720) :
    (s6PairOrb z1 z2).isSome = (s6Allowed z1 && s6Allowed z2 && s6Allowed (s6Group.mul (s6Group.inv z1) z2)) := by
  cases hco : s6ClassOrb z1 with
  | none => have ha1 : s6Allowed z1 = false := by rw [← s6ClassOrb_some_iff z1, hco]; rfl
            unfold s6PairOrb; simp [hco, ha1]
  | some r1 =>
    have ha1 : s6Allowed z1 = true := by rw [← s6ClassOrb_some_iff z1, hco]; rfl
    have hr := s6ClassOrb_lt5_and_rep z1 r1 hco
    let h := conjToClassRep z1; let y := s6Group.conj h z2; let k : Fin 5 := ⟨r1.val, hr.1⟩
    have hp : s6PairOrb z1 z2 = redPairOrb k y := by rw [← s6PairOrb_conj h z1 z2, hr.2]; exact s6PairOrb_at_clsRep k y
    rw [hp, ha1, Bool.true_and]; unfold redPairOrb redPairOrbRaw; rw [optFin42_isSome_eq_blt]
    have hck := allFinFast_true (redProps_all k) y; simp only [Bool.and_eq_true] at hck
    rw [beq_iff_eq.mp hck.1.1.1.1, ← s6Allowed_eq_blt5, ← s6Mul_inv_val_eq_fastRaw]
    have hd : classOrbRawTree.get (s6Group.mul (s6Group.inv (s6ClsRep ⟨r1.val, by omega⟩)) y).val =
              classOrbRaw (s6Group.mul (s6Group.inv (s6ClsRep ⟨r1.val, by omega⟩)) y) := rfl
    rw [hd, ← s6Allowed_eq_blt5, s6Allowed_conj h z2]
    have hre : s6ClsRep ⟨r1.val, by omega⟩ = s6Group.conj h z1 := hr.2.symm
    rw [hre]; dsimp only [y]; rw [← s6Group.conj_inv, ← s6Group.conj_mul, s6Allowed_conj]

theorem s6PairOrb_swap (z1 z2 : Fin 720) : s6PairOrb z2 z1 = s6PairOrb z1 z2 := by
  by_cases h1 : s6Allowed z1 = true
  · have hsome : (s6ClassOrb z1).isSome = true := by rw [s6ClassOrb_some_iff]; exact h1
    cases hco : s6ClassOrb z1 with
    | none => simp [hco] at hsome
    | some r1 =>
      have hr := s6ClassOrb_lt5_and_rep z1 r1 hco
      let h := conjToClassRep z1; let y := s6Group.conj h z2; let k : Fin 5 := ⟨r1.val, hr.1⟩
      rw [← s6PairOrb_conj h z2 z1, ← s6PairOrb_conj h z1 z2, hr.2, s6PairOrb_at_clsRep k y, s6PairOrb_eq_optFast]
      have hck := allFinFast_true (redProps_all k) y; simp only [Bool.and_eq_true] at hck
      exact congrArg optFin42 (beq_iff_eq.mp hck.1.1.2)
  · have ha1 := Bool.eq_false_iff.mpr h1
    have hnone1 : (s6PairOrb z1 z2).isSome = false := by rw [s6PairOrb_some_iff, ha1]; rfl
    have hnone2 : (s6PairOrb z2 z1).isSome = false := by rw [s6PairOrb_some_iff, ha1, Bool.and_false, Bool.false_and]
    cases hp1 : s6PairOrb z1 z2 with
    | some _ => simp [hp1] at hnone1
    | none => cases hp2 : s6PairOrb z2 z1 with | some _ => simp [hp2] at hnone2 | none => rfl

theorem s6PairOrb_s2 (z1 z2 : Fin 720) :
    s6PairOrb (s6Group.inv z1) (s6Group.mul (s6Group.inv z1) z2) = s6PairOrb z1 z2 := by
  by_cases h1 : s6Allowed z1 = true
  · have hsome : (s6ClassOrb z1).isSome = true := by rw [s6ClassOrb_some_iff]; exact h1
    cases hco : s6ClassOrb z1 with
    | none => simp [hco] at hsome
    | some r1 =>
      have hr := s6ClassOrb_lt5_and_rep z1 r1 hco
      let h := conjToClassRep z1; let y := s6Group.conj h z2; let k : Fin 5 := ⟨r1.val, hr.1⟩
      rw [← s6PairOrb_conj h (s6Group.inv z1) _, ← s6PairOrb_conj h z1 z2,
          s6Group.conj_inv, s6Group.conj_mul, s6Group.conj_inv, hr.2, s6PairOrb_at_clsRep k y, s6PairOrb_eq_optFast]
      have hck := allFinFast_true (redProps_all k) y; simp only [Bool.and_eq_true] at hck
      have h2 := beq_iff_eq.mp hck.1.2
      rw [fin720_eq_mul_inv] at h2
      exact congrArg optFin42 h2
  · have ha1 := Bool.eq_false_iff.mpr h1
    have ha1i : s6Allowed (s6Group.inv z1) = false := by rw [s6Allowed_inv, ha1]
    have hnone1 : (s6PairOrb z1 z2).isSome = false := by rw [s6PairOrb_some_iff, ha1]; rfl
    have hnone2 : (s6PairOrb (s6Group.inv z1) (s6Group.mul (s6Group.inv z1) z2)).isSome = false := by rw [s6PairOrb_some_iff, ha1i]; rfl
    cases hp1 : s6PairOrb z1 z2 with
    | some _ => simp [hp1] at hnone1
    | none => cases hp2 : s6PairOrb (s6Group.inv z1) (s6Group.mul (s6Group.inv z1) z2) with | some _ => simp [hp2] at hnone2 | none => rfl

theorem s6PairOrb_s3 (s : Fin 6) (z1 z2 : Fin 720) :
    s6PairOrb (s6Group.s3Act s z1 z2).1 (s6Group.s3Act s z1 z2).2 = s6PairOrb z1 z2 := by
  rcases s with ⟨sv, hs⟩; match sv, hs with
  | 0, _ => rfl | 1, _ => exact s6PairOrb_swap z1 z2 | 2, _ => exact s6PairOrb_s2 z1 z2
  | 3, _ => simp only [FinGroup.s3Act]; rw [s6PairOrb_swap, s6PairOrb_s2]
  | 4, _ => simp only [FinGroup.s3Act]; rw [s6PairOrb_s2, s6PairOrb_swap]
  | 5, _ => simp only [FinGroup.s3Act]; rw [s6PairOrb_swap, s6PairOrb_s2, s6PairOrb_swap]

theorem s6PairOrb_eq_zero_iff (z1 z2 : Fin 720) :
    s6PairOrb z1 z2 = some ⟨0, by omega⟩ ↔ z1 = s6Group.e ∧ z2 = s6Group.e := by
  constructor
  · intro hp; cases hco : s6ClassOrb z1 with
    | none => unfold s6PairOrb at hp; simp [hco] at hp
    | some r1 =>
      have hr := s6ClassOrb_lt5_and_rep z1 r1 hco
      let h := conjToClassRep z1; let y := s6Group.conj h z2; let k : Fin 5 := ⟨r1.val, hr.1⟩
      have hp' : redPairOrb k y = some ⟨0, by omega⟩ := by rw [← s6PairOrb_at_clsRep k y, ← hr.2, s6PairOrb_conj]; exact hp
      have hraw0 : (redPairOrbRawNat k.val y.val == 0) = true := by
        have := optFin42_beq_iff (redPairOrbRawNat k.val y.val) ⟨0, by omega⟩
        change (redPairOrb k y == some ⟨0, by omega⟩) = _ at this
        rw [hp'] at this; exact this.symm.trans (beq_self_eq_true _)
      have hck := allFinFast_true (redProps_all k) y; simp only [Bool.and_eq_true] at hck
      have heq0 := beq_iff_eq.mp hck.1.1.1.2
      rw [hraw0] at heq0
      have ⟨hk0, hy0⟩ := Bool.and_eq_true_iff.mp heq0.symm
      have hz1 : z1 = s6Group.e := (s6ClassOrb_eq_zero_iff z1).mp (by rw [hco]; congr 1; exact Fin.ext (beq_iff_eq.mp hk0))
      have hy_e : y = s6Group.e := Fin.ext (beq_iff_eq.mp hy0)
      have hz2 : z2 = s6Group.e := by have := congrArg (s6Group.conj (s6Group.inv h)) hy_e; rw [s6Group.conj_inv_left, s6Group.conj_e_right] at this; exact this
      exact ⟨hz1, hz2⟩
  · rintro ⟨h1, h2⟩; subst h1; subst h2
    have he : s6ClsRep ⟨0, by omega⟩ = s6Group.e := rfl
    have h0 := s6PairOrb_at_clsRep ⟨0, by omega⟩ s6Group.e
    rw [he] at h0; rw [h0]; exact s6ClassOrb_e

theorem s6PairOrb_e_right (z : Fin 720) : s6PairOrb s6Group.e z = s6ClassOrb z := by
  have he : s6ClsRep ⟨0, by omega⟩ = s6Group.e := rfl; rw [← he, s6PairOrb_at_clsRep ⟨0, by omega⟩ z]; rfl
theorem s6PairOrb_e_left (z : Fin 720) : s6PairOrb z s6Group.e = s6ClassOrb z := by rw [s6PairOrb_swap, s6PairOrb_e_right]
theorem s6PairOrb_diag (z : Fin 720) : s6PairOrb z z = s6ClassOrb z := by rw [← s6PairOrb_s2 z z, s6Group.mul_inv_left, s6PairOrb_e_left, s6ClassOrb_inv]

theorem s6PairOrb_only_degen_of_cls (r : Fin 42) (z1 z2 : Fin 720)
    (hr0 : r.val ≠ 0) (hcls : 0 < s6ClsSize r) (hp : s6PairOrb z1 z2 = some r) :
    (z1 = s6Group.e ∧ s6ClassOrb z2 = some r) ∨ (z2 = s6Group.e ∧ s6ClassOrb z1 = some r) ∨ (z1 = z2 ∧ s6ClassOrb z1 = some r) := by
  cases hco : s6ClassOrb z1 with
  | none => unfold s6PairOrb at hp; simp [hco] at hp
  | some r1 =>
    have hr := s6ClassOrb_lt5_and_rep z1 r1 hco
    let h := conjToClassRep z1; let y := s6Group.conj h z2; let k : Fin 5 := ⟨r1.val, hr.1⟩
    have hred : redPairOrb k y = some r := by rw [← s6PairOrb_at_clsRep k y, ← hr.2, s6PairOrb_conj]; exact hp
    have hraw_eq : redPairOrbRawNat k.val y.val = r.val := beq_iff_eq.mp (by
      have := optFin42_beq_iff (redPairOrbRawNat k.val y.val) r
      change (redPairOrb k y == some r) = _ at this
      rw [hred] at this; exact this.symm.trans (beq_self_eq_true _))
    have hck := (Bool.and_eq_true_iff.mp (allFinFast_true (redProps_all k) y)).2
    rw [hraw_eq] at hck
    have hblt42 : Nat.blt r.val 42 = true := Nat.blt_eq.mpr r.isLt
    have hne0 : (r.val == 0) = false := beq_false_of_ne hr0
    have hcsz_ne : (s6ClsSizeTree.get r.val == 0) = false := beq_false_of_ne (by
      unfold s6ClsSize at hcls; have hlt := Int.ofNat_lt.mp hcls; omega)
    simp only [hblt42, hne0, hcsz_ne, Bool.not_false, Bool.and_self, ↓reduceIte, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hck
    have hre_z1 : s6ClsRep ⟨r1.val, by omega⟩ = s6Group.conj h z1 := hr.2.symm
    rcases hck with (⟨ha, hb⟩ | ⟨ha, hb⟩) | ⟨ha, hb⟩
    · left
      have hck_e : s6ClsRep ⟨r1.val, by omega⟩ = s6Group.e := Fin.ext ha
      rw [hre_z1] at hck_e
      have hz1 : z1 = s6Group.e := by have := congrArg (s6Group.conj (s6Group.inv h)) hck_e; rw [s6Group.conj_inv_left, s6Group.conj_e_right] at this; exact this
      have hco_y : s6ClassOrb y = some r := beq_iff_eq.mp (by unfold s6ClassOrb; rw [optFin42_beq_iff]; exact beq_iff_eq.mpr hb)
      rw [s6ClassOrb_conj h z2] at hco_y; exact ⟨hz1, hco_y⟩
    · right; left
      have hy_e : y = s6Group.e := Fin.ext ha
      have hz2 : z2 = s6Group.e := by have := congrArg (s6Group.conj (s6Group.inv h)) hy_e; rw [s6Group.conj_inv_left, s6Group.conj_e_right] at this; exact this
      have hco_ck : s6ClassOrb (s6ClsRep ⟨r1.val, by omega⟩) = some r := beq_iff_eq.mp (by unfold s6ClassOrb; rw [optFin42_beq_iff]; exact beq_iff_eq.mpr hb)
      rw [hre_z1, s6ClassOrb_conj h z1, hco] at hco_ck; exact ⟨hz2, hco_ck⟩
    · right; right
      have hck_y : s6ClsRep ⟨r1.val, by omega⟩ = y := Fin.ext ha
      rw [hre_z1] at hck_y
      have hz12 : z1 = z2 := by have := congrArg (s6Group.conj (s6Group.inv h)) hck_y; rw [s6Group.conj_inv_left, s6Group.conj_inv_left] at this; exact this
      have hco_ck : s6ClassOrb (s6ClsRep ⟨r1.val, by omega⟩) = some r := beq_iff_eq.mp (by unfold s6ClassOrb; rw [optFin42_beq_iff]; exact beq_iff_eq.mpr hb)
      rw [hre_z1, s6ClassOrb_conj h z1, hco] at hco_ck; exact ⟨hz12, hco_ck⟩

end GodelAscension.Cayley_AC_6_4_Group
