/-
  Erdős #128 Pure Lean 4 Certificate: Fast Pure-Kernel Balanced-Tree Primitives
  & Canonical Extension Soundness (`ext_step_iso_fast`).
  Uses ONLY GMP fast-path Nat operations (`Nat.add`, `Nat.sub`, `Nat.mul`, `Nat.div`,
  `Nat.mod`, `Nat.pow`, `Nat.beq`, `Nat.blt`) + balanced binary trees (`NatTree`, `IntTree`,
  `MatTree`) so 100% pure-kernel `rfl` verification completes in seconds with ZERO `native_decide`!
  ZERO Mathlib, ZERO sorry, ZERO axioms!
-/

import NutzV9_Types
import NutzV9_CanonVerify

namespace NutzV9.Fast

open NutzV9 NutzV9.Canon

/-! ### 1. Balanced Binary Trees (`NatTree`, `IntTree`, `MatTree`) -/

inductive NatTree where
  | leaf (v : Nat)
  | node (l r : NatTree)

inductive IntTree where
  | leaf (v : Int)
  | node (l r : IntTree)

inductive MatTree where
  | leaf (row : IntTree)
  | node (l r : MatTree)

def NatTree.get : NatTree → Nat → Nat
  | .leaf v, _ => v
  | .node l r, n => if Nat.beq (Nat.mod n 2) 0 then l.get (Nat.div n 2) else r.get (Nat.div n 2)

def IntTree.get : IntTree → Nat → Int
  | .leaf v, _ => v
  | .node l r, n => if Nat.beq (Nat.mod n 2) 0 then l.get (Nat.div n 2) else r.get (Nat.div n 2)

def MatTree.get : MatTree → Nat → Nat → Int
  | .leaf row, _, c => row.get c
  | .node l r, a, c => if Nat.beq (Nat.mod a 2) 0 then l.get (Nat.div a 2) c else r.get (Nat.div a 2) c

def splitEO {α : Type} : List α → List α × List α
  | [] => ([], [])
  | [x] => ([x], [])
  | x :: y :: rest =>
    let (es, os) := splitEO rest
    (x :: es, y :: os)

def buildNatTreeL : Nat → List Nat → NatTree
  | 0, x :: _ => .leaf x
  | 0, [] => .leaf 0
  | d + 1, xs =>
    let (es, os) := splitEO xs
    .node (buildNatTreeL d es) (buildNatTreeL d os)

def buildIntTreeL : Nat → List Int → IntTree
  | 0, x :: _ => .leaf x
  | 0, [] => .leaf 0
  | d + 1, xs =>
    let (es, os) := splitEO xs
    .node (buildIntTreeL d es) (buildIntTreeL d os)

def buildMatTreeL : Nat → List IntTree → MatTree
  | 0, x :: _ => .leaf x
  | 0, [] => .leaf (.leaf 0)
  | d + 1, xs =>
    let (es, os) := splitEO xs
    .node (buildMatTreeL d es) (buildMatTreeL d os)

theorem splitEO_getD {α : Type} (d0 : α) (xs : List α) :
    (∀ k : Nat, (splitEO xs).1.getD k d0 = xs.getD (2 * k) d0) ∧
    (∀ k : Nat, (splitEO xs).2.getD k d0 = xs.getD (2 * k + 1) d0) := by
  match xs with
  | [] =>
    constructor <;> intro k <;> simp [splitEO, List.getD]
  | [x] =>
    constructor
    · intro k
      cases k with
      | zero => simp [splitEO, List.getD]
      | succ k' =>
        have hnone : ([x] : List α)[2 * (k' + 1)]? = none := List.getElem?_eq_none (by simp; omega)
        simp [splitEO, List.getD, hnone]
    · intro k
      have hnone : ([x] : List α)[2 * k + 1]? = none := List.getElem?_eq_none (by simp)
      simp [splitEO, List.getD, hnone]
  | x :: y :: rest =>
    have ih := splitEO_getD d0 rest
    constructor
    · intro k
      cases k with
      | zero => simp [splitEO, List.getD]
      | succ k' =>
        simp only [splitEO, List.getD]
        have hidx : 2 * (k' + 1) = (2 * k') + 2 := by omega
        rw [hidx]
        simpa [List.getD] using ih.1 k'
    · intro k
      cases k with
      | zero => simp [splitEO, List.getD]
      | succ k' =>
        simp only [splitEO, List.getD]
        have hidx : 2 * (k' + 1) + 1 = (2 * k' + 1) + 2 := by omega
        rw [hidx]
        simpa [List.getD] using ih.2 k'

theorem buildNatTreeL_get (d : Nat) (xs : List Nat) (i : Nat) (hi : i < 2 ^ d) :
    (buildNatTreeL d xs).get i = xs.getD i 0 := by
  induction d generalizing xs i with
  | zero =>
    have hi0 : i = 0 := by simp at hi; omega
    subst hi0
    cases xs <;> simp [buildNatTreeL, NatTree.get, List.getD]
  | succ d ih =>
    simp only [buildNatTreeL, NatTree.get]
    have hpow : 2 ^ (d + 1) = 2 * 2 ^ d := by rw [Nat.pow_succ]; omega
    have hdiv_lt : i / 2 < 2 ^ d := by omega
    by_cases hev : i % 2 = 0
    · have hbeq : Nat.beq (Nat.mod i 2) 0 = true := Nat.beq_eq.mpr hev
      rw [if_pos hbeq]
      change (buildNatTreeL d (splitEO xs).1).get (i / 2) = xs.getD i 0
      rw [ih _ _ hdiv_lt, (splitEO_getD 0 xs).1 (i / 2)]
      have hmul : 2 * (i / 2) = i := by omega
      rw [hmul]
    · have hbeq : Nat.beq (Nat.mod i 2) 0 = false := by
        cases h : Nat.beq (Nat.mod i 2) 0
        · rfl
        · exfalso; exact hev (Nat.eq_of_beq_eq_true h)
      rw [if_neg (by simp [hbeq])]
      change (buildNatTreeL d (splitEO xs).2).get (i / 2) = xs.getD i 0
      rw [ih _ _ hdiv_lt, (splitEO_getD 0 xs).2 (i / 2)]
      have hmul : 2 * (i / 2) + 1 = i := by omega
      rw [hmul]

theorem buildIntTreeL_get (d : Nat) (xs : List Int) (i : Nat) (hi : i < 2 ^ d) :
    (buildIntTreeL d xs).get i = xs.getD i 0 := by
  induction d generalizing xs i with
  | zero =>
    have hi0 : i = 0 := by simp at hi; omega
    subst hi0
    cases xs <;> simp [buildIntTreeL, IntTree.get, List.getD]
  | succ d ih =>
    simp only [buildIntTreeL, IntTree.get]
    have hpow : 2 ^ (d + 1) = 2 * 2 ^ d := by rw [Nat.pow_succ]; omega
    have hdiv_lt : i / 2 < 2 ^ d := by omega
    by_cases hev : i % 2 = 0
    · have hbeq : Nat.beq (Nat.mod i 2) 0 = true := Nat.beq_eq.mpr hev
      rw [if_pos hbeq]
      change (buildIntTreeL d (splitEO xs).1).get (i / 2) = xs.getD i 0
      rw [ih _ _ hdiv_lt, (splitEO_getD 0 xs).1 (i / 2)]
      have hmul : 2 * (i / 2) = i := by omega
      rw [hmul]
    · have hbeq : Nat.beq (Nat.mod i 2) 0 = false := by
        cases h : Nat.beq (Nat.mod i 2) 0
        · rfl
        · exfalso; exact hev (Nat.eq_of_beq_eq_true h)
      rw [if_neg (by simp [hbeq])]
      change (buildIntTreeL d (splitEO xs).2).get (i / 2) = xs.getD i 0
      rw [ih _ _ hdiv_lt, (splitEO_getD 0 xs).2 (i / 2)]
      have hmul : 2 * (i / 2) + 1 = i := by omega
      rw [hmul]

theorem list_getD_eq_array_get! {α : Type} [Inhabited α] (arr : Array α) (i : Nat) (hi : i < arr.size) :
    arr.toList.getD i default = arr[i]! := by
  rw [List.getD_eq_getElem?_getD, getElem!_def]
  have h1 : arr[i]? = some arr[i] := getElem?_pos arr i hi
  have h2 : arr.toList[i]? = some arr.toList[i] := getElem?_pos arr.toList i (by simpa using hi)
  rw [h1, h2]
  rfl

/-! ### 2. GMP-Fast-Path Canonical Table Checker & Equivalence to `hedge` -/

@[inline] def bitP (m b : Nat) : Bool := Nat.beq (Nat.mod (Nat.div m (Nat.pow 2 b)) 2) 1

@[inline] def eidxP (n u v : Nat) : Nat :=
  if Nat.blt u v then Nat.add (Nat.div (Nat.mul u (Nat.sub (Nat.sub (Nat.mul 2 n) u) 1)) 2) (Nat.sub (Nat.sub v u) 1)
  else Nat.add (Nat.div (Nat.mul v (Nat.sub (Nat.sub (Nat.mul 2 n) v) 1)) 2) (Nat.sub (Nat.sub u v) 1)

@[inline] def hedgeP (n mask u v : Nat) : Bool :=
  if Nat.beq u v then false else bitP mask (eidxP n u v)

@[inline] def hedgeExtP (k bm att u v : Nat) : Bool :=
  if Nat.beq u v then false
  else if Nat.beq u k then bitP att v
  else if Nat.beq v k then bitP att u
  else hedgeP k bm u v

@[inline] def unpackNidP (w : Nat) : Nat := Nat.mod w 256
@[inline] def unpackPermP (w i : Nat) : Nat := Nat.mod (Nat.div w (Nat.mul 256 (Nat.pow 8 i))) 8

def isIndepJ (k bm att i : Nat) : Nat → Bool
  | 0 => true
  | j + 1 => (if bitP att j then !hedgeP k bm j i else true) && isIndepJ k bm att i j

def isIndepI (k bm att : Nat) : Nat → Bool
  | 0 => true
  | i + 1 => (if bitP att i then isIndepJ k bm att i i else true) && isIndepI k bm att i

def isIndepP (k bm att : Nat) : Bool := isIndepI k bm att k

def isValidPermJ (w pi : Nat) : Nat → Bool
  | 0 => true
  | j + 1 => !(Nat.beq (unpackPermP w j) pi) && isValidPermJ w pi j

def isValidPermI (n w : Nat) : Nat → Bool
  | 0 => true
  | i + 1 =>
    let pi := unpackPermP w i
    Nat.blt pi n && isValidPermJ w pi i && isValidPermI n w i

def isValidPermP (n : Nat) (fixed0 : Bool) (w : Nat) : Bool :=
  (if fixed0 && Nat.blt 0 n then Nat.beq (unpackPermP w 0) 0 else true) && isValidPermI n w n

def checkEdgesExtJ (k bm att w nextMask i pi : Nat) : Nat → Bool
  | 0 => true
  | j + 1 =>
    let pj := unpackPermP w j
    (hedgeExtP k bm att pj pi == bitP nextMask (eidxP (k + 1) j i)) &&
    checkEdgesExtJ k bm att w nextMask i pi j

def checkEdgesExtI (k bm att w nextMask : Nat) : Nat → Bool
  | 0 => true
  | i + 1 =>
    let pi := unpackPermP w i
    checkEdgesExtJ k bm att w nextMask i pi i && checkEdgesExtI k bm att w nextMask i

def checkEdgesExtP (k bm att w nextMask : Nat) : Bool :=
  checkEdgesExtI k bm att w nextMask (k + 1)

def checkRowP (k : Nat) (fixed0 : Bool) (bm : Nat) (nextSz : Nat) (nextTree : NatTree) (row : List Nat) : Bool :=
  let rec go (att : Nat) : List Nat → Bool
    | [] => Nat.beq att (Nat.pow 2 k)
    | w :: rest =>
      if isIndepP k bm att then
        let nid := unpackNidP w
        Nat.blt nid nextSz &&
        isValidPermP (k + 1) fixed0 w &&
        checkEdgesExtP k bm att w (nextTree.get nid) &&
        go (Nat.add att 1) rest
      else go (Nat.add att 1) rest
  go 0 row

theorem bitP_eq_testBit (m b : Nat) : bitP m b = m.testBit b := by
  unfold bitP
  rw [← testBit_eq_bit, Nat.shiftRight_eq_div_pow, Nat.and_one_is_mod]
  apply Bool.eq_iff_iff.mpr
  simp only [Nat.beq_eq, beq_iff_eq]
  rfl

private def checkEidxPEq : Bool :=
  allLt 8 fun n =>
    allLt n fun u =>
      allLt n fun v =>
        Nat.beq (eidxP n u v) (eidx n u v)

private theorem checkEidxPEq_true : checkEidxPEq = true := rfl

theorem eidxP_eq_eidx {n u v : Nat} (hn : n ≤ 7) (hu : u < n) (hv : v < n) :
    eidxP n u v = eidx n u v := by
  have h := (allLt_iff 8 _).mp checkEidxPEq_true n (by omega)
  have h := (allLt_iff n _).mp h u hu
  have h := (allLt_iff n _).mp h v hv
  exact Nat.eq_of_beq_eq_true h

theorem hedgeP_eq_hedge {n mask u v : Nat} (hn : n ≤ 7) (hu : u < n) (hv : v < n) :
    hedgeP n mask u v = hedge n mask u v := by
  unfold hedgeP hedge
  by_cases heq : u = v
  · subst heq; simp
  · have h1 : Nat.beq u v = false := by
      cases h : Nat.beq u v
      · rfl
      · exfalso; exact heq (Nat.eq_of_beq_eq_true h)
    have h2 : (u == v) = false := beq_false_of_ne heq
    simp only [h1, h2, Bool.false_eq_true, ↓reduceIte]
    rw [bitP_eq_testBit, testBit_eq_bit, eidxP_eq_eidx hn hu hv]

theorem hedgeExtP_sym {k bm att u v : Nat} (hk : k ≤ 6) (hu : u < k + 1) (hv : v < k + 1) :
    hedgeExtP k bm att u v = hedgeExtP k bm att v u := by
  unfold hedgeExtP
  by_cases heq : u = v
  · subst heq; simp
  · have h1 : Nat.beq u v = false := by cases h : Nat.beq u v; rfl; exfalso; exact heq (Nat.eq_of_beq_eq_true h)
    have h2 : Nat.beq v u = false := by cases h : Nat.beq v u; rfl; exfalso; exact heq (Nat.eq_of_beq_eq_true h).symm
    simp only [h1, h2, Bool.false_eq_true, ↓reduceIte]
    by_cases huk : u = k
    · subst huk
      have hbu : Nat.beq u u = true := Nat.beq_eq.mpr rfl
      simp only [hbu, h2, Bool.false_eq_true, ↓reduceIte]
    · by_cases hvk : v = k
      · subst hvk
        have hbv : Nat.beq v v = true := Nat.beq_eq.mpr rfl
        simp only [hbv, h1, Bool.false_eq_true, ↓reduceIte]
      · have huk' : Nat.beq u k = false := by cases h : Nat.beq u k; rfl; exfalso; exact huk (Nat.eq_of_beq_eq_true h)
        have hvk' : Nat.beq v k = false := by cases h : Nat.beq v k; rfl; exfalso; exact hvk (Nat.eq_of_beq_eq_true h)
        simp only [huk', hvk', Bool.false_eq_true, ↓reduceIte]
        rw [hedgeP_eq_hedge (by omega) (by omega) (by omega),
            hedgeP_eq_hedge (by omega) (by omega) (by omega), hedge_sym]

theorem checkRowP_at {k : Nat} {fixed0 : Bool} {bm nextSz : Nat} {nextTree : NatTree} {row : List Nat}
    (hchk : checkRowP k fixed0 bm nextSz nextTree row = true)
    (att : Nat) (hatt : att < 2 ^ k) (hind : isIndepP k bm att = true) :
    let w := row.getD att 0
    let nid := unpackNidP w
    nid < nextSz ∧
    isValidPermP (k + 1) fixed0 w = true ∧
    checkEdgesExtP k bm att w (nextTree.get nid) = true := by
  have aux : ∀ (base : Nat) (xs : List Nat),
      checkRowP.go k fixed0 bm nextSz nextTree base xs = true →
      ∀ (idx : Nat), base ≤ idx → idx < 2 ^ k → isIndepP k bm idx = true →
      let w := xs.getD (idx - base) 0
      let nid := unpackNidP w
      nid < nextSz ∧ isValidPermP (k + 1) fixed0 w = true ∧ checkEdgesExtP k bm idx w (nextTree.get nid) = true := by
    intro base xs
    induction xs generalizing base with
    | nil =>
      intro hgo idx hge hlt _
      simp only [checkRowP.go] at hgo
      have heq : base = 2 ^ k := Nat.eq_of_beq_eq_true hgo
      omega
    | cons w rest ih =>
      intro hgo idx hge hlt hi
      simp only [checkRowP.go] at hgo
      by_cases hEq : idx = base
      · subst hEq
        simp only [hi, ↓reduceIte, Bool.and_eq_true, Nat.sub_self, List.getD] at hgo ⊢
        exact ⟨Nat.blt_eq.mp hgo.1.1.1, hgo.1.1.2, hgo.1.2⟩
      · have hgt : base + 1 ≤ idx := by omega
        have hrest : checkRowP.go k fixed0 bm nextSz nextTree (Nat.add base 1) rest = true := by
          by_cases hb : isIndepP k bm base = true
          · simp only [hb, ↓reduceIte, Bool.and_eq_true] at hgo; exact hgo.2
          · simp only [hb, ↓reduceIte] at hgo; exact hgo
        have hstep := ih (Nat.add base 1) hrest idx hgt hlt hi
        have hsub : idx - base = (idx - (base + 1)) + 1 := by omega
        simpa [hsub, List.getD] using hstep
  simpa using aux 0 row hchk att (Nat.zero_le att) hatt hind

/-! ### 3. One-Step Symbolic Soundness Using `checkRowP` (`ext_step_iso_fast`) -/

theorem ext_step_iso_fast {k : Nat} (hk : k ≤ 6) (fixed0 : Bool)
    (prevMask : Nat) (nextMasks : Array Nat) (hnext_sz : nextMasks.size ≤ 128)
    (row : List Nat)
    (hchk : checkRowP k fixed0 prevMask nextMasks.size (buildNatTreeL 7 nextMasks.toList) row = true)
    (H : Fin (k + 1) → Fin (k + 1) → Bool)
    (hsym : ∀ u v, H u v = H v u)
    (htf : ∀ u v w, H u v = true → H v w = true → H u w = false)
    (π : Fin k → Fin k) (hπ_inj : ∀ a b, π a = π b → a = b)
    (hπ0 : fixed0 = true → ∀ h0 : 0 < k, π ⟨0, h0⟩ = ⟨0, h0⟩)
    (hmatch : ∀ i j : Fin k, H (π i).castSucc (π j).castSucc = hedge k prevMask i.val j.val) :
    ∃ (nid : Nat) (hnid : nid < nextMasks.size) (π' : Fin (k + 1) → Fin (k + 1)),
      (∀ a b, π' a = π' b → a = b) ∧
      (fixed0 = true → π' ⟨0, by omega⟩ = ⟨0, by omega⟩) ∧
      (∀ i j : Fin (k + 1), H (π' i) (π' j) = hedge (k + 1) nextMasks[nid]! i.val j.val) := by
  let att := mkAtt k (fun u => H (π u).castSucc (Fin.last k))
  have hatt_lt : att < 2 ^ k := by
    have h := mkAtt_lt k (fun u => H (π u).castSucc (Fin.last k))
    simpa [Nat.shiftLeft_eq] using h
  have hind : isIndepP k prevMask att = true := by
    unfold isIndepP
    have goJ_ok : ∀ (i m : Nat), i < k → m ≤ i → bitP att i = true →
        isIndepJ k prevMask att i m = true := by
      intro i m hik hmi hbi
      induction m with
      | zero => rfl
      | succ j ih =>
        simp only [isIndepJ, Bool.and_eq_true]
        refine ⟨?_, ih (by omega)⟩
        by_cases hbj : bitP att j = true
        · rw [if_pos hbj]
          have hi_e : H (π ⟨i, hik⟩).castSucc (Fin.last k) = true := by
            have ht := testBit_mkAtt k (fun u => H (π u).castSucc (Fin.last k)) ⟨i, hik⟩
            rw [bitP_eq_testBit] at hbi
            exact ht.symm.trans hbi
          have hj_e : H (π ⟨j, by omega⟩).castSucc (Fin.last k) = true := by
            have ht := testBit_mkAtt k (fun u => H (π u).castSucc (Fin.last k)) ⟨j, by omega⟩
            rw [bitP_eq_testBit] at hbj
            exact ht.symm.trans hbj
          have hno : H (π ⟨j, by omega⟩).castSucc (π ⟨i, hik⟩).castSucc = false :=
            htf (π ⟨j, by omega⟩).castSucc (Fin.last k) (π ⟨i, hik⟩).castSucc hj_e (by rw [hsym]; exact hi_e)
          rw [hedgeP_eq_hedge (by omega) (by omega) hik, ← hmatch ⟨j, by omega⟩ ⟨i, hik⟩, hno]
          rfl
        · rw [if_neg hbj]
    have goI_ok : ∀ m : Nat, m ≤ k → isIndepI k prevMask att m = true := by
      intro m hmk
      induction m with
      | zero => rfl
      | succ i ih =>
        simp only [isIndepI, Bool.and_eq_true]
        refine ⟨?_, ih (by omega)⟩
        by_cases hbi : bitP att i = true
        · rw [if_pos hbi]; exact goJ_ok i i (by omega) (Nat.le_refl i) hbi
        · rw [if_neg hbi]
    exact goI_ok k (Nat.le_refl k)
  obtain ⟨hnid, hw_perm, hw_edges⟩ := checkRowP_at hchk att hatt_lt hind
  let w := row.getD att 0
  let nid := unpackNidP w
  have hnid' : nid < nextMasks.size := hnid
  have htree_eq : (buildNatTreeL 7 nextMasks.toList).get nid = nextMasks[nid]! := by
    rw [buildNatTreeL_get 7 nextMasks.toList nid (by omega)]
    exact list_getD_eq_array_get! nextMasks nid hnid'
  rw [htree_eq] at hw_edges
  unfold isValidPermP at hw_perm
  simp only [Bool.and_eq_true] at hw_perm
  have hgoI_mem : ∀ (m : Nat), isValidPermI (k + 1) w m = true →
      (∀ i < m, unpackPermP w i < k + 1) ∧
      (∀ i < m, ∀ j < i, unpackPermP w j ≠ unpackPermP w i) := by
    intro m
    induction m with
    | zero => intro _; exact ⟨fun _ h => by omega, fun _ h => by omega⟩
    | succ m ih =>
      intro hm
      simp only [isValidPermI, Bool.and_eq_true] at hm
      have ⟨ih_lt, ih_ne⟩ := ih hm.2
      have hgoJ : ∀ (r : Nat), isValidPermJ w (unpackPermP w m) r = true →
          ∀ j < r, unpackPermP w j ≠ unpackPermP w m := by
        intro r
        induction r with
        | zero => intro _ _ hj; omega
        | succ r ihr =>
          intro hr j hj
          simp only [isValidPermJ, Bool.and_eq_true] at hr
          by_cases hEq : j = r
          · subst hEq
            intro hbad
            have hbt : Nat.beq (unpackPermP w j) (unpackPermP w m) = true := Nat.beq_eq.mpr hbad
            rw [hbt] at hr; exact Bool.noConfusion hr.1
          · exact ihr hr.2 j (by omega)
      refine ⟨fun i hi => ?_, fun i hi j hji => ?_⟩
      · by_cases him : i = m
        · subst him; exact Nat.blt_eq.mp hm.1.1
        · exact ih_lt i (by omega)
      · by_cases him : i = m
        · subst him; exact hgoJ i hm.1.2 j hji
        · exact ih_ne i (by omega) j hji
  obtain ⟨hw_lt, hw_ne⟩ := hgoI_mem (k + 1) hw_perm.2
  have hw_inj : ∀ a b : Fin (k + 1), unpackPermP w a.val = unpackPermP w b.val → a = b := by
    intro a b hab
    by_cases hlt : a.val < b.val
    · exfalso; exact hw_ne b.val b.isLt a.val hlt hab
    · by_cases hgt : b.val < a.val
      · exfalso; exact hw_ne a.val a.isLt b.val hgt hab.symm
      · exact Fin.ext (by omega)
  have hed_lt : ∀ i j : Nat, j < i → i < k + 1 →
      hedgeExtP k prevMask att (unpackPermP w j) (unpackPermP w i) =
      bitP nextMasks[nid]! (eidxP (k + 1) j i) := by
    unfold checkEdgesExtP at hw_edges
    have auxI : ∀ m, checkEdgesExtI k prevMask att w nextMasks[nid]! m = true →
        ∀ i < m, ∀ j < i,
          hedgeExtP k prevMask att (unpackPermP w j) (unpackPermP w i) =
          bitP nextMasks[nid]! (eidxP (k + 1) j i) := by
      intro m
      induction m with
      | zero => intro _ _ hi; omega
      | succ m ih =>
        intro hm i hi j hji
        simp only [checkEdgesExtI, Bool.and_eq_true] at hm
        by_cases him : i = m
        · subst him
          have auxJ : ∀ r, checkEdgesExtJ k prevMask att w nextMasks[nid]! i (unpackPermP w i) r = true →
              ∀ j < r, hedgeExtP k prevMask att (unpackPermP w j) (unpackPermP w i) =
                bitP nextMasks[nid]! (eidxP (k + 1) j i) := by
            intro r
            induction r with
            | zero => intro _ _ hj; omega
            | succ r ihr =>
              intro hr j hj
              simp only [checkEdgesExtJ, Bool.and_eq_true] at hr
              by_cases hjr : j = r
              · subst hjr; exact eq_of_beq hr.1
              · exact ihr hr.2 j (by omega)
          exact auxJ i hm.1 j hji
        · exact ih hm.2 i (by omega) j hji
    exact fun i j hji hi => auxI (k + 1) hw_edges i hi j hji
  let liftπ : Fin (k + 1) → Fin (k + 1) := fun u =>
    if h : u.val < k then (π ⟨u.val, h⟩).castSucc else Fin.last k
  have hlift_inj : ∀ u v : Fin (k + 1), liftπ u = liftπ v → u = v := by
    intro u v huv
    dsimp [liftπ] at huv
    by_cases hu : u.val < k <;> by_cases hv : v.val < k
    · simp only [hu, hv, ↓reduceDIte] at huv
      have hv1 : (π ⟨u.val, hu⟩).castSucc.val = (π ⟨v.val, hv⟩).castSucc.val := congrArg Fin.val huv
      have h2 := hπ_inj ⟨u.val, hu⟩ ⟨v.val, hv⟩ (Fin.ext hv1)
      have hv2 : (⟨u.val, hu⟩ : Fin k).val = (⟨v.val, hv⟩ : Fin k).val := congrArg Fin.val h2
      exact Fin.ext hv2
    · simp only [hu, hv, ↓reduceDIte] at huv
      have hv1 := congrArg Fin.val huv
      have hlt := (π ⟨u.val, hu⟩).isLt
      simp [Fin.castSucc, Fin.last] at hv1; omega
    · simp only [hu, hv, ↓reduceDIte] at huv
      have hv1 := congrArg Fin.val huv.symm
      have hlt := (π ⟨v.val, hv⟩).isLt
      simp [Fin.castSucc, Fin.last] at hv1; omega
    · exact Fin.ext (by have := u.isLt; have := v.isLt; omega)
  let π' : Fin (k + 1) → Fin (k + 1) := fun i => liftπ ⟨unpackPermP w i.val, hw_lt i.val i.isLt⟩
  refine ⟨nid, hnid', π', ?_, ?_, ?_⟩
  · intro a b hab
    exact hw_inj a b (congrArg Fin.val (hlift_inj _ _ hab))
  · intro hfix
    have h0w : unpackPermP w 0 = 0 := by
      have h1 := hw_perm.1
      have hpos : Nat.blt 0 (k + 1) = true := Nat.blt_eq.mpr (by omega)
      simp only [hfix, hpos, Bool.and_self, ↓reduceIte] at h1
      exact Nat.eq_of_beq_eq_true h1
    dsimp [π', liftπ]
    simp only [h0w]
    by_cases hk0 : 0 < k
    · simp only [hk0, ↓reduceDIte, hπ0 hfix hk0]; rfl
    · have hk_eq : k = 0 := by omega
      subst hk_eq; rfl
  · intro i j
    have hself : ∀ x : Fin (k + 1), H x x = false := by
      intro x
      apply Decidable.byContradiction; intro htr
      have htr' : H x x = true := by cases h : H x x <;> simp_all
      have hbad := htf x x x htr' htr'
      rw [htr'] at hbad; exact Bool.noConfusion hbad
    have hmatch_ext : ∀ u v : Fin (k + 1), H (liftπ u) (liftπ v) = hedgeExtP k prevMask att u.val v.val := by
      intro u v
      dsimp [liftπ]
      unfold hedgeExtP
      by_cases heq : u.val = v.val
      · have hbeq : Nat.beq u.val v.val = true := Nat.beq_eq.mpr heq
        rw [if_pos hbeq]
        have hfin : u = v := Fin.ext heq
        subst hfin; exact hself _
      · have hbeq : Nat.beq u.val v.val = false := by cases h : Nat.beq u.val v.val; rfl; exfalso; exact heq (Nat.eq_of_beq_eq_true h)
        simp only [hbeq, Bool.false_eq_true, ↓reduceIte]
        by_cases huk : u.val = k
        · have hbu : Nat.beq u.val k = true := Nat.beq_eq.mpr huk
          have hvlt : v.val < k := by have := v.isLt; omega
          simp only [hbu, ↓reduceIte]
          rw [dif_neg (by omega : ¬ u.val < k), dif_pos hvlt, bitP_eq_testBit, hsym]
          exact (testBit_mkAtt k (fun z => H (π z).castSucc (Fin.last k)) ⟨v.val, hvlt⟩).symm
        · have hbu : Nat.beq u.val k = false := by cases h : Nat.beq u.val k; rfl; exfalso; exact huk (Nat.eq_of_beq_eq_true h)
          simp only [hbu, Bool.false_eq_true, ↓reduceIte]
          by_cases hvk : v.val = k
          · have hbv : Nat.beq v.val k = true := Nat.beq_eq.mpr hvk
            have hult : u.val < k := by have := u.isLt; omega
            simp only [hbv, ↓reduceIte]
            rw [dif_pos hult, dif_neg (by omega : ¬ v.val < k), bitP_eq_testBit]
            exact (testBit_mkAtt k (fun z => H (π z).castSucc (Fin.last k)) ⟨u.val, hult⟩).symm
          · have hbv : Nat.beq v.val k = false := by cases h : Nat.beq v.val k; rfl; exfalso; exact hvk (Nat.eq_of_beq_eq_true h)
            have hult : u.val < k := by have := u.isLt; omega
            have hvlt : v.val < k := by have := v.isLt; omega
            simp only [hbv, Bool.false_eq_true, ↓reduceIte]
            rw [dif_pos hult, dif_pos hvlt, hedgeP_eq_hedge (by omega) hult hvlt]
            exact hmatch ⟨u.val, hult⟩ ⟨v.val, hvlt⟩
    rw [hmatch_ext]
    by_cases heq : i.val = j.val
    · have hfin : i = j := Fin.ext heq
      subst hfin
      simp [hedgeExtP, hedge]
    · by_cases hlt : i.val < j.val
      · have h1 := hed_lt j.val i.val hlt j.isLt
        rw [h1, ← hedgeP_eq_hedge (by omega) i.isLt j.isLt]
        unfold hedgeP
        have hbeq : Nat.beq i.val j.val = false := by cases h : Nat.beq i.val j.val; rfl; exfalso; exact heq (Nat.eq_of_beq_eq_true h)
        simp only [hbeq, Bool.false_eq_true, ↓reduceIte]
      · have hgt : j.val < i.val := by omega
        have h1 := hed_lt i.val j.val hgt i.isLt
        rw [hedgeExtP_sym hk (hw_lt i.val i.isLt) (hw_lt j.val j.isLt), h1]
        rw [hedge_sym, ← hedgeP_eq_hedge (by omega) j.isLt i.isLt]
        unfold hedgeP
        have hbeq : Nat.beq j.val i.val = false := by cases h : Nat.beq j.val i.val; rfl; exfalso; exact heq (Nat.eq_of_beq_eq_true h).symm
        simp only [hbeq, Bool.false_eq_true, ↓reduceIte]

/-- Check a chunk of rows `start .. start + count - 1` cleanly via List traversal (zero `Array.get!`). -/
def checkRowRange (k : Nat) (fixed0 : Bool) (nextSz : Nat) (nextTree : NatTree)
    (bms : List Nat) (rows : List (Array Nat)) : Bool :=
  match bms, rows with
  | [], [] => true
  | bm :: bs, r :: rs =>
    checkRowP k fixed0 bm nextSz nextTree r.toList && checkRowRange k fixed0 nextSz nextTree bs rs
  | _, _ => false

theorem checkRowRange_at {k : Nat} {fixed0 : Bool} {nextSz : Nat} {nextTree : NatTree}
    {bms : List Nat} {rows : List (Array Nat)}
    (hchk : checkRowRange k fixed0 nextSz nextTree bms rows = true)
    (c : Nat) (hc : c < bms.length) :
    checkRowP k fixed0 (bms.getD c 0) nextSz nextTree ((rows.getD c #[]).toList) = true := by
  induction bms generalizing rows c with
  | nil => simp at hc
  | cons bm bs ih =>
    cases rows with
    | nil => simp [checkRowRange] at hchk
    | cons r rs =>
      simp only [checkRowRange, Bool.and_eq_true] at hchk
      cases c with
      | zero => simpa [List.getD] using hchk.1
      | succ c' =>
        have hc' : c' < bs.length := by simp at hc; omega
        simpa [List.getD] using ih hchk.2 c' hc'

theorem checkRowRange_array_at {k : Nat} {fixed0 : Bool} {prevMasks nextMasks : Array Nat}
    {ext : Array (Array Nat)}
    (hchk : checkRowRange k fixed0 nextMasks.size (buildNatTreeL 7 nextMasks.toList) prevMasks.toList ext.toList = true)
    (c : Nat) (hc : c < prevMasks.size) :
    checkRowP k fixed0 prevMasks[c]! nextMasks.size (buildNatTreeL 7 nextMasks.toList) (ext.toList.getD c #[]).toList = true := by
  have h := checkRowRange_at hchk c (by simpa using hc)
  have heq : prevMasks.toList.getD c 0 = prevMasks[c]! := list_getD_eq_array_get! prevMasks c hc
  rwa [heq] at h

theorem checkRowRange_append {k : Nat} {fixed0 : Bool} {nextSz : Nat} {nextTree : NatTree}
    (b1 b2 : List Nat) (r1 r2 : List (Array Nat)) (hlen : b1.length = r1.length)
    (h1 : checkRowRange k fixed0 nextSz nextTree b1 r1 = true)
    (h2 : checkRowRange k fixed0 nextSz nextTree b2 r2 = true) :
    checkRowRange k fixed0 nextSz nextTree (b1 ++ b2) (r1 ++ r2) = true := by
  induction b1 generalizing r1 with
  | nil =>
    cases r1 with
    | nil => exact h2
    | cons _ _ => simp at hlen
  | cons b bs ih =>
    cases r1 with
    | nil => simp at hlen
    | cons r rs =>
      simp only [List.cons_append, checkRowRange, Bool.and_eq_true] at h1 ⊢
      exact ⟨h1.1, ih rs (by simp at hlen; omega) h1.2⟩

theorem checkRowRange_split {k : Nat} {fixed0 : Bool} {nextSz : Nat} {nextTree : NatTree}
    (bms : List Nat) (rows : List (Array Nat)) (m : Nat)
    (h1 : checkRowRange k fixed0 nextSz nextTree (bms.take m) (rows.take m) = true)
    (h2 : checkRowRange k fixed0 nextSz nextTree (bms.drop m) (rows.drop m) = true)
    (hlen : bms.length = rows.length) :
    checkRowRange k fixed0 nextSz nextTree bms rows = true := by
  have h := checkRowRange_append (bms.take m) (bms.drop m) (rows.take m) (rows.drop m)
    (by simp [hlen]) h1 h2
  rwa [List.take_append_drop, List.take_append_drop] at h

end NutzV9.Fast
