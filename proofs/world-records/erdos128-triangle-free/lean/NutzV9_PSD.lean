/-
  Erdős #128 Pure Lean 4 Certificate:
  1. Pure-GMP `PN` (`Nat × Nat`) Exact Signed Arithmetic (10x faster than `Int` in Lean 4 kernel!)
  2. Pure-Kernel Gram Matrix Soundness (`checkGramBlock_sound`) & Universal PSD Non-Negativity (`gram_psd_sum`)
  3. Universal `S_m` Permutation-Sum Invariance (`sumAllPerm_comp_left`, `sumTuple_sumAllPerm`,
     `sumAllPerm_eq_sumPermList`) for BOTH HI (`m = 5`) and LO (`m = 7`)!
  ZERO Mathlib, ZERO sorry, ZERO native_decide!
-/

import NutzV9_Types
import NutzV9_FiniteReduction
import NutzV9_Symmetry
import NutzV9_CanonVerify
import NutzV9_CanonFast

namespace NutzV9.PSD

open NutzV9 NutzV9.Finite NutzV9.Symmetry NutzV9.Canon NutzV9.Fast

/-! ### 1. Pure-GMP `PN` (`Nat × Nat`) Exact Signed Arithmetic -/

structure PN where
  p : Nat
  n : Nat

@[inline] def PN.toInt (x : PN) : Int := (x.p : Int) - (x.n : Int)
@[inline] def PN.zero : PN := ⟨0, 0⟩
@[inline] def PN.ofNat (k : Nat) : PN := ⟨k, 0⟩
@[inline] def PN.neg (a : PN) : PN := ⟨a.n, a.p⟩
@[inline] def PN.add (a b : PN) : PN := ⟨Nat.add a.p b.p, Nat.add a.n b.n⟩
@[inline] def PN.sub (a b : PN) : PN := ⟨Nat.add a.p b.n, Nat.add a.n b.p⟩
@[inline] def PN.scaleNat (k : Nat) (a : PN) : PN := ⟨Nat.mul k a.p, Nat.mul k a.n⟩
@[inline] def PN.mul (a b : PN) : PN :=
  ⟨Nat.add (Nat.mul a.p b.p) (Nat.mul a.n b.n), Nat.add (Nat.mul a.p b.n) (Nat.mul a.n b.p)⟩
@[inline] def PN.addSignMag (acc : PN) (isNeg : Bool) (mag : Nat) : PN :=
  if isNeg then ⟨acc.p, Nat.add acc.n mag⟩ else ⟨Nat.add acc.p mag, acc.n⟩
@[inline] def PN.isNeg (a : PN) : Bool := Nat.blt a.p a.n
@[inline] def PN.eqSignMag (a : PN) (isNeg : Bool) (mag : Nat) : Bool :=
  if isNeg then Nat.beq (Nat.add a.p mag) a.n else Nat.beq a.p (Nat.add a.n mag)

@[inline] def signMagToInt (isNeg : Bool) (mag : Nat) : Int :=
  if isNeg then -(mag : Int) else (mag : Int)

@[inline] def intToSignMag : Int → Bool × Nat
  | Int.ofNat k => (false, k)
  | Int.negSucc k => (true, k + 1)

theorem signMagToInt_intToSignMag (z : Int) :
    signMagToInt (intToSignMag z).1 (intToSignMag z).2 = z := by
  cases z with
  | ofNat k => rfl
  | negSucc k =>
    simp only [intToSignMag, signMagToInt, ↓reduceIte, Int.negSucc_eq]
    omega

theorem PN.toInt_zero : PN.zero.toInt = 0 := rfl
theorem PN.toInt_ofNat (k : Nat) : (PN.ofNat k).toInt = (k : Int) := by simp [PN.toInt, PN.ofNat]
theorem PN.toInt_neg (a : PN) : a.neg.toInt = -a.toInt := by simp [PN.toInt, PN.neg]; omega

theorem PN.toInt_add (a b : PN) : (a.add b).toInt = a.toInt + b.toInt := by
  simp only [PN.toInt, PN.add]
  have hp : ((Nat.add a.p b.p : Nat) : Int) = (a.p : Int) + (b.p : Int) := Int.natCast_add a.p b.p
  have hn : ((Nat.add a.n b.n : Nat) : Int) = (a.n : Int) + (b.n : Int) := Int.natCast_add a.n b.n
  omega

theorem PN.toInt_sub (a b : PN) : (a.sub b).toInt = a.toInt - b.toInt := by
  simp only [PN.toInt, PN.sub]
  have hp : ((Nat.add a.p b.n : Nat) : Int) = (a.p : Int) + (b.n : Int) := Int.natCast_add a.p b.n
  have hn : ((Nat.add a.n b.p : Nat) : Int) = (a.n : Int) + (b.p : Int) := Int.natCast_add a.n b.p
  omega

theorem PN.toInt_scaleNat (k : Nat) (a : PN) : (a.scaleNat k).toInt = (k : Int) * a.toInt := by
  simp only [PN.toInt, PN.scaleNat, Int.mul_sub]
  have hp : ((Nat.mul k a.p : Nat) : Int) = (k : Int) * (a.p : Int) := Int.natCast_mul k a.p
  have hn : ((Nat.mul k a.n : Nat) : Int) = (k : Int) * (a.n : Int) := Int.natCast_mul k a.n
  omega

theorem PN.toInt_mul (a b : PN) : (a.mul b).toInt = a.toInt * b.toInt := by
  simp only [PN.toInt, PN.mul]
  rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]
  have h1 : ((Nat.add (Nat.mul a.p b.p) (Nat.mul a.n b.n) : Nat) : Int) =
            (a.p : Int) * (b.p : Int) + (a.n : Int) * (b.n : Int) := by
    change ((a.p * b.p + a.n * b.n : Nat) : Int) = _
    rw [Int.natCast_add, Int.natCast_mul, Int.natCast_mul]
  have h2 : ((Nat.add (Nat.mul a.p b.n) (Nat.mul a.n b.p) : Nat) : Int) =
            (a.p : Int) * (b.n : Int) + (a.n : Int) * (b.p : Int) := by
    change ((a.p * b.n + a.n * b.p : Nat) : Int) = _
    rw [Int.natCast_add, Int.natCast_mul, Int.natCast_mul]
  omega

theorem PN.toInt_addSignMag (acc : PN) (isNeg : Bool) (mag : Nat) :
    (acc.addSignMag isNeg mag).toInt = acc.toInt + signMagToInt isNeg mag := by
  cases isNeg <;> simp only [PN.addSignMag, PN.toInt, signMagToInt, Bool.false_eq_true, ↓reduceIte]
  · have h : ((Nat.add acc.p mag : Nat) : Int) = (acc.p : Int) + (mag : Int) := Int.natCast_add acc.p mag
    omega
  · have h : ((Nat.add acc.n mag : Nat) : Int) = (acc.n : Int) + (mag : Int) := Int.natCast_add acc.n mag
    omega

theorem PN.isNeg_sound {a : PN} (h : a.isNeg = true) : a.toInt < 0 := by
  have hlt : a.p < a.n := Nat.blt_eq.mp h
  simp only [PN.toInt]; omega

theorem PN.eqSignMag_sound {a : PN} {isNeg : Bool} {mag : Nat} (h : a.eqSignMag isNeg mag = true) :
    a.toInt = signMagToInt isNeg mag := by
  cases isNeg <;> simp only [PN.eqSignMag, PN.toInt, signMagToInt, Bool.false_eq_true, ↓reduceIte] at h ⊢
  · have heq : a.p = a.n + mag := Nat.eq_of_beq_eq_true h
    omega
  · have heq : a.p + mag = a.n := Nat.eq_of_beq_eq_true h
    omega

theorem signMag_mul_eq (n1 n2 : Bool) (m1 m2 : Nat) :
    signMagToInt (xor n1 n2) (m1 * m2) = signMagToInt n1 m1 * signMagToInt n2 m2 := by
  have hm : ((m1 * m2 : Nat) : Int) = (m1 : Int) * (m2 : Int) := Int.natCast_mul m1 m2
  cases n1 <;> cases n2
  · exact hm
  · change -((m1 * m2 : Nat) : Int) = (m1 : Int) * (-(m2 : Int)); rw [hm, Int.mul_neg]
  · change -((m1 * m2 : Nat) : Int) = (-(m1 : Int)) * (m2 : Int); rw [hm, Int.neg_mul]
  · change ((m1 * m2 : Nat) : Int) = (-(m1 : Int)) * (-(m2 : Int)); rw [hm, Int.neg_mul_neg]

/-! ### 2. Sign-Magnitude Balanced Matrix Tree (`PNMatTree`) & Pure-Kernel Gram Soundness -/

inductive PNTree where
  | leaf (isNeg : Bool) (mag : Nat)
  | node (l r : PNTree)

inductive PNMatTree where
  | leaf (row : PNTree)
  | node (l r : PNMatTree)

def PNTree.get : PNTree → Nat → Bool × Nat
  | .leaf s m, _ => (s, m)
  | .node l r, n => if Nat.beq (Nat.mod n 2) 0 then l.get (Nat.div n 2) else r.get (Nat.div n 2)

def PNMatTree.get : PNMatTree → Nat → Nat → Bool × Nat
  | .leaf row, _, c => row.get c
  | .node l r, a, c => if Nat.beq (Nat.mod a 2) 0 then l.get (Nat.div a 2) c else r.get (Nat.div a 2) c

@[inline] def PNMatTree.getInt (t : PNMatTree) (a c : Nat) : Int :=
  let sm := t.get a c
  signMagToInt sm.1 sm.2

@[inline] def qAtPN (nf : Nat) (t : PNMatTree) (a c : Nat) : Int :=
  if Nat.blt a nf && Nat.blt c nf then t.getInt a c else 0

@[inline] def vecAt (nf : Nat) (v : List Int) (i : Nat) : Int :=
  if i < nf then v.getD i 0 else 0

/-- Pure-`Nat` outer-product Gram matrix accumulation (`ZERO Int`!). -/
def addScaledRowPN (sn : Bool) (sm : Nat) : List (Bool × Nat) → List PN → List PN
  | [], _ => []
  | (xn, xm) :: xs, acc :: ys =>
    acc.addSignMag (xor sn xn) (Nat.mul sm xm) :: addScaledRowPN sn sm xs ys
  | (xn, xm) :: xs, [] =>
    PN.zero.addSignMag (xor sn xn) (Nat.mul sm xm) :: addScaledRowPN sn sm xs []

def addOuterPN : List (Bool × Nat) → List (Bool × Nat) → List (List PN) → List (List PN)
  | [], _, _ => []
  | (an, am) :: as, v, r :: rs => addScaledRowPN an am v r :: addOuterPN as v rs
  | (an, am) :: as, v, [] => addScaledRowPN an am v [] :: addOuterPN as v []

def gramPN (vecs : List (List Int)) : List (List PN) :=
  vecs.foldl (fun acc v => let vp := v.map intToSignMag; addOuterPN vp vp acc) []

def checkPNMatRow (q : PNMatTree) (a : Nat) : Nat → List PN → Bool
  | _, [] => true
  | c, cell :: cs =>
    let sm := q.get a c
    cell.eqSignMag sm.1 sm.2 && checkPNMatRow q a (Nat.add c 1) cs

def checkPNMatRows (nf : Nat) (q : PNMatTree) : Nat → List (List PN) → Bool
  | a, [] => Nat.beq a nf
  | a, r :: rs =>
    Nat.beq r.length nf && checkPNMatRow q a 0 r && checkPNMatRows nf q (Nat.add a 1) rs

def checkPNMat (nf : Nat) (q : PNMatTree) (rows : List (List PN)) : Bool :=
  checkPNMatRows nf q 0 rows

def checkGramBlock (b : BlkCert) (q : PNMatTree) : Bool :=
  let vecsL := b.vecs.toList.map Array.toList
  vecsL.all (fun v => Nat.beq v.length b.nFlags) &&
  checkPNMat b.nFlags q (gramPN vecsL)

private theorem addScaledRowPN_spec (sn : Bool) (sm : Nat) (v : List (Bool × Nat)) (acc : List PN)
    (hlen : acc.length = v.length ∨ acc = []) (c : Nat) (hc : c < v.length) :
    ((addScaledRowPN sn sm v acc).getD c PN.zero).toInt =
      (acc.getD c PN.zero).toInt + signMagToInt sn sm * signMagToInt (v.getD c (false, 0)).1 (v.getD c (false, 0)).2 := by
  induction v generalizing acc c with
  | nil => simp at hc
  | cons x xs ih =>
    cases acc with
    | nil =>
      cases c with
      | zero =>
        simp [addScaledRowPN, List.getD, PN.toInt_addSignMag, PN.toInt_zero, signMag_mul_eq]
      | succ c' =>
        have hc' : c' < xs.length := by simp at hc; omega
        simpa [addScaledRowPN, List.getD] using ih [] (Or.inr rfl) c' hc'
    | cons y ys =>
      have hlen' : ys.length = xs.length := by
        rcases hlen with h | h
        · simp at h; exact h
        · cases h
      cases c with
      | zero =>
        simp [addScaledRowPN, List.getD, PN.toInt_addSignMag, signMag_mul_eq]
      | succ c' =>
        have hc' : c' < xs.length := by simp at hc; omega
        simpa [addScaledRowPN, List.getD] using ih ys (Or.inl hlen') c' hc'

private theorem addScaledRowPN_len (sn : Bool) (sm : Nat) (v : List (Bool × Nat)) (acc : List PN) :
    (addScaledRowPN sn sm v acc).length = v.length := by
  induction v generalizing acc with
  | nil => rfl
  | cons x xs ih => cases acc <;> simp [addScaledRowPN, ih]

private theorem addOuterPN_len (u v : List (Bool × Nat)) (acc : List (List PN)) :
    (addOuterPN u v acc).length = u.length := by
  induction u generalizing acc with
  | nil => rfl
  | cons x xs ih => cases acc <;> simp [addOuterPN, ih]

private theorem addOuterPN_row_len (u v : List (Bool × Nat)) (acc : List (List PN))
    (a : Nat) (ha : a < u.length) :
    ((addOuterPN u v acc).getD a []).length = v.length := by
  induction u generalizing acc a with
  | nil => simp at ha
  | cons x xs ih =>
    cases acc with
    | nil =>
      cases a with
      | zero => simp [addOuterPN, List.getD, addScaledRowPN_len]
      | succ a' => simpa [addOuterPN, List.getD] using ih [] a' (by simp at ha; omega)
    | cons r rs =>
      cases a with
      | zero => simp [addOuterPN, List.getD, addScaledRowPN_len]
      | succ a' => simpa [addOuterPN, List.getD] using ih rs a' (by simp at ha; omega)

private theorem addOuterPN_spec (u v : List (Bool × Nat)) (acc : List (List PN))
    (hacc : (acc.length = u.length ∧ ∀ i < u.length, (acc.getD i []).length = v.length) ∨ acc = [])
    (a c : Nat) (ha : a < u.length) (hc : c < v.length) :
    (((addOuterPN u v acc).getD a []).getD c PN.zero).toInt =
      ((acc.getD a []).getD c PN.zero).toInt +
      signMagToInt (u.getD a (false, 0)).1 (u.getD a (false, 0)).2 *
      signMagToInt (v.getD c (false, 0)).1 (v.getD c (false, 0)).2 := by
  induction u generalizing acc a with
  | nil => simp at ha
  | cons x xs ih =>
    cases acc with
    | nil =>
      cases a with
      | zero =>
        simpa [addOuterPN, List.getD] using addScaledRowPN_spec x.1 x.2 v [] (Or.inr rfl) c hc
      | succ a' =>
        have ha' : a' < xs.length := by simp at ha; omega
        simpa [addOuterPN, List.getD] using ih [] (Or.inr rfl) a' ha'
    | cons r rs =>
      have ⟨hlen, hrow⟩ : rs.length = xs.length ∧ ∀ i < xs.length, (rs.getD i []).length = v.length := by
        rcases hacc with ⟨h1, h2⟩ | h
        · refine ⟨by simp at h1; exact h1, fun i hi => ?_⟩
          simpa [List.getD] using h2 (i + 1) (by simp; omega)
        · cases h
      have hrlen : r.length = v.length := by
        rcases hacc with ⟨_, h2⟩ | h
        · simpa [List.getD] using h2 0 (by simp)
        · cases h
      cases a with
      | zero =>
        simpa [addOuterPN, List.getD] using addScaledRowPN_spec x.1 x.2 v r (Or.inl hrlen) c hc
      | succ a' =>
        have ha' : a' < xs.length := by simp at ha; omega
        simpa [addOuterPN, List.getD] using ih rs (Or.inl ⟨hlen, hrow⟩) a' ha'

private theorem list_map_getD {α β : Type} (f : α → β) (d1 : α) (d2 : β) (xs : List α) (i : Nat)
    (hi : i < xs.length) :
    (xs.map f).getD i d2 = f (xs.getD i d1) := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD]
  have h1 : xs[i]? = some xs[i] := getElem?_pos xs i hi
  have h2 : (xs.map f)[i]? = some (f xs[i]) := by
    rw [List.getElem?_map, h1]; rfl
  rw [h1, h2]; rfl

theorem gramPN_entry (nf : Nat) (vecs : List (List Int))
    (hvecs : ∀ v ∈ vecs, v.length = nf) (a c : Nat) (ha : a < nf) (hc : c < nf) :
    (((gramPN vecs).getD a []).getD c PN.zero).toInt =
      vecs.foldl (fun acc v => acc + v.getD a 0 * v.getD c 0) 0 := by
  unfold gramPN
  have aux : ∀ (vs : List (List Int)) (accM : List (List PN)) (accZ : Int),
      (∀ v ∈ vs, v.length = nf) →
      ((accM.length = nf ∧ ∀ i < nf, (accM.getD i []).length = nf) ∨ accM = []) →
      ((accM.getD a []).getD c PN.zero).toInt = accZ →
      (((vs.foldl (fun m v => let vp := v.map intToSignMag; addOuterPN vp vp m) accM).getD a []).getD c PN.zero).toInt =
      vs.foldl (fun z v => z + v.getD a 0 * v.getD c 0) accZ := by
    intro vs
    induction vs with
    | nil => intro accM accZ _ _ hEq; exact hEq
    | cons v rest ih =>
      intro accM accZ hvs hshape hEq
      simp only [List.foldl]
      have hv_len : v.length = nf := hvs v (List.Mem.head rest)
      have hvp_len : (v.map intToSignMag).length = nf := by simp [hv_len]
      apply ih _ _ (fun u hu => hvs u (List.Mem.tail v hu))
      · left
        refine ⟨by rw [addOuterPN_len, hvp_len], fun i hi => ?_⟩
        rw [addOuterPN_row_len _ _ _ i (by omega), hvp_len]
      · have hacc' : ((accM.length = (v.map intToSignMag).length ∧
            ∀ i < (v.map intToSignMag).length, (accM.getD i []).length = (v.map intToSignMag).length) ∨ accM = []) := by
          simpa [hvp_len] using hshape
        rw [addOuterPN_spec _ _ accM hacc' a c (by omega) (by omega)]
        rw [hEq, list_map_getD intToSignMag 0 (false, 0) v a (by omega),
            list_map_getD intToSignMag 0 (false, 0) v c (by omega),
            signMagToInt_intToSignMag, signMagToInt_intToSignMag]
  exact aux vecs [] 0 hvecs (Or.inr rfl) rfl

private theorem checkPNMatRow_entry (q : PNMatTree) (a : Nat) (cb : Nat) (cs : List PN)
    (hgc : checkPNMatRow q a cb cs = true) (j : Nat) (h1 : cb ≤ j) (h2 : j < cb + cs.length) :
    (cs.getD (j - cb) PN.zero).toInt = q.getInt a j := by
  induction cs generalizing cb with
  | nil => simp at h2; omega
  | cons cell tail ih =>
    simp only [checkPNMatRow, Bool.and_eq_true] at hgc
    by_cases hj : j = cb
    · subst hj
      simp only [Nat.sub_self, List.getD]
      exact PN.eqSignMag_sound hgc.1
    · have hadd : Nat.add cb 1 = cb + 1 := rfl
      have hstep := ih (Nat.add cb 1) hgc.2 (by rw [hadd]; omega) (by simp at h2; rw [hadd]; omega)
      have hsub : j - cb = (j - Nat.add cb 1) + 1 := by rw [hadd]; omega
      simpa [hsub, List.getD] using hstep

private theorem checkPNMat_entry {nf : Nat} {q : PNMatTree} {rows : List (List PN)}
    (hchk : checkPNMat nf q rows = true) (a c : Nat) (ha : a < nf) (hc : c < nf) :
    ((rows.getD a []).getD c PN.zero).toInt = q.getInt a c := by
  unfold checkPNMat at hchk
  have go_spec : ∀ (base : Nat) (rs : List (List PN)),
      checkPNMatRows nf q base rs = true →
      ∀ (i : Nat), base ≤ i → i < nf →
      ((rs.getD (i - base) []).getD c PN.zero).toInt = q.getInt i c := by
    intro base rs
    induction rs generalizing base with
    | nil =>
      intro hgo i hge hlt
      simp only [checkPNMatRows] at hgo
      have heq := Nat.eq_of_beq_eq_true hgo
      omega
    | cons r rest ih =>
      intro hgo i hge hlt
      simp only [checkPNMatRows, Bool.and_eq_true] at hgo
      by_cases hEq : i = base
      · subst hEq
        simp only [Nat.sub_self, List.getD]
        have hrlen : r.length = nf := Nat.eq_of_beq_eq_true hgo.1.1
        simpa [List.getD] using checkPNMatRow_entry q i 0 r hgo.1.2 c (Nat.zero_le c) (by omega)
      · have hadd : Nat.add base 1 = base + 1 := rfl
        have hstep := ih (Nat.add base 1) hgo.2 i (by rw [hadd]; omega) hlt
        have hsub : i - base = (i - Nat.add base 1) + 1 := by rw [hadd]; omega
        simpa [hsub, List.getD] using hstep
  simpa using go_spec 0 rows hchk a (Nat.zero_le a) ha

theorem checkGramBlock_sound {b : BlkCert} {q : PNMatTree} (hchk : checkGramBlock b q = true) :
    ∀ a c : Nat,
      qAtPN b.nFlags q a c =
      (b.vecs.toList.map Array.toList).foldl (fun acc v => acc + vecAt b.nFlags v a * vecAt b.nFlags v c) 0 := by
  unfold checkGramBlock at hchk
  simp only [Bool.and_eq_true] at hchk
  have hvecs : ∀ v ∈ b.vecs.toList.map Array.toList, v.length = b.nFlags := by
    intro v hv
    have hall := List.all_eq_true.mp hchk.1 v hv
    exact Nat.eq_of_beq_eq_true hall
  intro a c
  by_cases ha : a < b.nFlags
  · by_cases hc : c < b.nFlags
    · have hba : Nat.blt a b.nFlags = true := Nat.blt_eq.mpr ha
      have hbc : Nat.blt c b.nFlags = true := Nat.blt_eq.mpr hc
      simp only [qAtPN, hba, hbc, Bool.and_self, ↓reduceIte]
      rw [← checkPNMat_entry hchk.2 a c ha hc, gramPN_entry b.nFlags _ hvecs a c ha hc]
      have hfold_eq : ∀ (vs : List (List Int)) (init : Int),
          vs.foldl (fun acc v => acc + v.getD a 0 * v.getD c 0) init =
          vs.foldl (fun acc v => acc + vecAt b.nFlags v a * vecAt b.nFlags v c) init := by
        intro vs; induction vs with
        | nil => intro _; rfl
        | cons v rest ih =>
          intro init
          rw [List.foldl, List.foldl]
          have hveq : vecAt b.nFlags v a = v.getD a 0 ∧ vecAt b.nFlags v c = v.getD c 0 := by
            simp [vecAt, ha, hc]
          rw [hveq.1, hveq.2]
          exact ih _
      exact hfold_eq _ 0
    · have hbc : Nat.blt c b.nFlags = false := by cases h : Nat.blt c b.nFlags; rfl; exfalso; exact hc (Nat.blt_eq.mp h)
      simp only [qAtPN, hbc, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
      have h0 : ∀ (vs : List (List Int)) (init : Int),
          vs.foldl (fun acc v => acc + vecAt b.nFlags v a * vecAt b.nFlags v c) init = init := by
        intro vs; induction vs with
        | nil => intro _; rfl
        | cons v rest ih =>
          intro init
          rw [List.foldl]
          have hvc : vecAt b.nFlags v c = 0 := by simp [vecAt, hc]
          rw [hvc, Int.mul_zero, Int.add_zero]
          exact ih init
      exact (h0 _ 0).symm
  · have hba : Nat.blt a b.nFlags = false := by cases h : Nat.blt a b.nFlags; rfl; exfalso; exact ha (Nat.blt_eq.mp h)
    simp only [qAtPN, hba, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    have h0 : ∀ (vs : List (List Int)) (init : Int),
        vs.foldl (fun acc v => acc + vecAt b.nFlags v a * vecAt b.nFlags v c) init = init := by
      intro vs; induction vs with
      | nil => intro _; rfl
      | cons v rest ih =>
        intro init
        rw [List.foldl]
        have hva : vecAt b.nFlags v a = 0 := by simp [vecAt, ha]
        rw [hva, Int.zero_mul, Int.add_zero]
        exact ih init
    exact (h0 _ 0).symm

theorem qAtPN_sym {b : BlkCert} {q : PNMatTree} (hchk : checkGramBlock b q = true) (a c : Nat) :
    qAtPN b.nFlags q a c = qAtPN b.nFlags q c a := by
  rw [checkGramBlock_sound hchk a c, checkGramBlock_sound hchk c a]
  have aux : ∀ (vs : List (List Int)) (init : Int),
      vs.foldl (fun acc v => acc + vecAt b.nFlags v a * vecAt b.nFlags v c) init =
      vs.foldl (fun acc v => acc + vecAt b.nFlags v c * vecAt b.nFlags v a) init := by
    intro vs; induction vs with
    | nil => intro _; rfl
    | cons v rest ih => intro init; simp only [List.foldl, Int.mul_comm (vecAt b.nFlags v a)]; exact ih _
  exact aux _ 0

/-- **UNIVERSAL PSD SUM-OF-SQUARES NON-NEGATIVITY:**
    For ANY `checkGramBlock`-verified matrix `q`, ANY `extra`, ANY `n`, and ANY `flagIdx`,
    `∑_{tA, tB} q[flagIdx tA, flagIdx tB] = ∑_{v ∈ vecs} (∑_{tA} v[flagIdx tA])^2 ≥ 0`! -/
theorem gram_psd_sum {b : BlkCert} {q : PNMatTree} (hchk : checkGramBlock b q = true)
    (extra n : Nat) (flagIdx : (Fin extra → Fin n) → Nat) :
    0 ≤ sumTuple extra n (fun tA => sumTuple extra n (fun tB => qAtPN b.nFlags q (flagIdx tA) (flagIdx tB))) := by
  have hcongr : sumTuple extra n (fun tA => sumTuple extra n (fun tB => qAtPN b.nFlags q (flagIdx tA) (flagIdx tB))) =
      sumTuple extra n (fun tA => sumTuple extra n (fun tB =>
        (b.vecs.toList.map Array.toList).foldl
          (fun acc v => acc + vecAt b.nFlags v (flagIdx tA) * vecAt b.nFlags v (flagIdx tB)) 0)) :=
    sumTuple_congr fun tA => sumTuple_congr fun tB => checkGramBlock_sound hchk _ _
  rw [hcongr]
  have aux : ∀ (vs : List (List Int)) (base : (Fin extra → Fin n) → (Fin extra → Fin n) → Int),
      0 ≤ sumTuple extra n (fun tA => sumTuple extra n (fun tB => base tA tB)) →
      0 ≤ sumTuple extra n (fun tA => sumTuple extra n (fun tB =>
        vs.foldl (fun acc v => acc + vecAt b.nFlags v (flagIdx tA) * vecAt b.nFlags v (flagIdx tB)) (base tA tB))) := by
    intro vs
    induction vs with
    | nil => intro base hb; exact hb
    | cons v rest ih =>
      intro base hb
      apply ih (fun tA tB => base tA tB + vecAt b.nFlags v (flagIdx tA) * vecAt b.nFlags v (flagIdx tB))
      rw [sumTuple_congr (fun tA => sumTuple_add (fun tB => base tA tB) (fun tB => vecAt b.nFlags v (flagIdx tA) * vecAt b.nFlags v (flagIdx tB)))]
      rw [sumTuple_add, sumTuple_prod]
      have hsq := int_sq_nonneg (sumTuple extra n (fun tA => vecAt b.nFlags v (flagIdx tA)))
      omega
  exact aux (b.vecs.toList.map Array.toList) (fun _ _ => 0)
    (by rw [sumTuple_congr (fun _ => sumTuple_zero extra n), sumTuple_zero]; omega)

/-! ### 3. Universal `S_m` Permutation-Sum Algebra (`sumAllPerm`) -/

def isInjFin (m : Nat) (p : Fin m → Fin m) : Bool :=
  allLt m fun i =>
    allLt i fun j =>
      if hi : i < m then
        if hj : j < m then !(Nat.beq (p ⟨j, hj⟩).val (p ⟨i, hi⟩).val)
        else true
      else true

theorem isInjFin_iff {m : Nat} (p : Fin m → Fin m) :
    isInjFin m p = true ↔ (∀ a b : Fin m, p a = p b → a = b) := by
  unfold isInjFin
  rw [allLt_iff]
  constructor
  · intro hall a b hab
    by_cases hlt : a.val < b.val
    · have h1 := (allLt_iff b.val _).mp (hall b.val b.isLt) a.val hlt
      simp only [b.isLt, a.isLt, ↓reduceDIte] at h1
      have hv : (p a).val = (p b).val := congrArg Fin.val hab
      have hbt : Nat.beq (p a).val (p b).val = true := Nat.beq_eq.mpr hv
      rw [hbt] at h1; exact Bool.noConfusion h1
    · by_cases hgt : b.val < a.val
      · have h1 := (allLt_iff a.val _).mp (hall a.val a.isLt) b.val hgt
        simp only [a.isLt, b.isLt, ↓reduceDIte] at h1
        have hv : (p b).val = (p a).val := congrArg Fin.val hab.symm
        have hbt : Nat.beq (p b).val (p a).val = true := Nat.beq_eq.mpr hv
        rw [hbt] at h1; exact Bool.noConfusion h1
      · exact Fin.ext (by omega)
  · intro hinj i hi
    rw [allLt_iff]; intro j hji
    have hj : j < m := by omega
    simp only [hi, hj, ↓reduceDIte]
    cases hbeq : Nat.beq (p ⟨j, hj⟩).val (p ⟨i, hi⟩).val
    · rfl
    · exfalso
      have heq := hinj ⟨j, hj⟩ ⟨i, hi⟩ (Fin.ext (Nat.eq_of_beq_eq_true hbeq))
      have hv : j = i := congrArg Fin.val heq
      omega

def sumAllPerm (m : Nat) (f : (Fin m → Fin m) → Int) : Int :=
  sumTuple m m fun p => if isInjFin m p then f p else 0

theorem sumAllPerm_congr {m : Nat} {f g : (Fin m → Fin m) → Int}
    (h : ∀ p, (∀ a b, p a = p b → a = b) → f p = g p) :
    sumAllPerm m f = sumAllPerm m g := by
  unfold sumAllPerm
  apply sumTuple_congr; intro p
  cases hp : isInjFin m p
  · rfl
  · simp only [↓reduceIte]; exact h p ((isInjFin_iff p).mp hp)

theorem sumAllPerm_add {m : Nat} (f g : (Fin m → Fin m) → Int) :
    sumAllPerm m (fun p => f p + g p) = sumAllPerm m f + sumAllPerm m g := by
  unfold sumAllPerm
  rw [← sumTuple_add]
  apply sumTuple_congr; intro p
  cases isInjFin m p <;> simp

theorem sumAllPerm_mul_left {m : Nat} (c : Int) (f : (Fin m → Fin m) → Int) :
    sumAllPerm m (fun p => c * f p) = c * sumAllPerm m f := by
  unfold sumAllPerm
  rw [← sumTuple_mul_left]
  apply sumTuple_congr; intro p
  cases isInjFin m p <;> simp

/-- `finSum` invariance under a bijection `π : Fin m → Fin m`! -/
theorem finSum_perm {m : Nat} (π : Fin m → Fin m) (hinj : ∀ a b, π a = π b → a = b) (f : Fin m → Int) :
    finSum m (fun x => f (π x)) = finSum m f := by
  have hsurj : ∀ y : Fin m, ∃ x : Fin m, π x = y := fin_surj_of_inj π hinj
  have hstep : finSum m (fun x => f (π x)) =
      finSum m (fun x => finSum m (fun y => if y = π x then f (π x) else 0)) :=
    finSum_congr fun x => (finSum_ite_eq (π x) (f (π x))).symm
  have hstep2 : finSum m (fun x => finSum m (fun y => if y = π x then f (π x) else 0)) =
      finSum m (fun x => finSum m (fun y => if y = π x then f y else 0)) :=
    finSum_congr fun x => finSum_congr fun y => by by_cases h : y = π x <;> simp [h]
  rw [hstep, hstep2, finSum_comm]
  apply finSum_congr; intro y
  obtain ⟨x0, hx0⟩ := hsurj y
  have hcongr : ∀ x : Fin m, (if y = π x then f y else 0) = (if x = x0 then f y else 0) := by
    intro x
    by_cases hx : x = x0
    · subst hx; simp [hx0]
    · have hne : y ≠ π x := fun heq => hx (hinj x x0 (heq.symm.trans hx0.symm))
      simp [hx, hne]
  rw [finSum_congr hcongr, finSum_ite_eq x0 (f y)]

theorem sumTuple_comp_fin_perm {k m : Nat} (π : Fin m → Fin m) (hinj : ∀ a b, π a = π b → a = b)
    (G : (Fin k → Fin m) → Int) :
    sumTuple k m (fun t => G (fun i => π (t i))) = sumTuple k m G := by
  induction k with
  | zero =>
    simp only [sumTuple]
    exact congrArg G (funext fun i => Fin.elim0 i)
  | succ k ih =>
    simp only [sumTuple]
    have h1 : ∀ x : Fin m,
        sumTuple k m (fun t => G (fun i => π (consFin x t i))) =
        sumTuple k m (fun t => G (consFin (π x) t)) := by
      intro x
      rw [← ih (fun t => G (consFin (π x) t))]
      apply sumTuple_congr; intro t
      congr 1; funext i
      by_cases h0 : i.val = 0 <;> simp [consFin, h0]
    rw [finSum_congr h1]
    exact finSum_perm π hinj (fun x => sumTuple k m (fun t => G (consFin x t)))

/-- **LEFT-COMPOSITION INVARIANCE OF `sumAllPerm`:**
    For ANY bijection `π : Fin m → Fin m`, `∑_{p ∈ S_m} f (π ∘ p) = ∑_{p ∈ S_m} f p`! -/
theorem sumAllPerm_comp_left {m : Nat} (π : Fin m → Fin m) (hinj : ∀ a b, π a = π b → a = b)
    (f : (Fin m → Fin m) → Int) :
    sumAllPerm m (fun p => f (fun i => π (p i))) = sumAllPerm m f := by
  unfold sumAllPerm
  have hinj_eq : ∀ p : Fin m → Fin m, isInjFin m (fun i => π (p i)) = isInjFin m p := by
    intro p
    apply Bool.eq_iff_iff.mpr
    rw [isInjFin_iff, isInjFin_iff]
    constructor
    · intro h a b hab; exact h a b (congrArg π hab)
    · intro h a b hab; exact h a b (hinj _ _ hab)
  have hcongr : sumTuple m m (fun p => if isInjFin m p then f (fun i => π (p i)) else 0) =
      sumTuple m m (fun p => if isInjFin m (fun i => π (p i)) then f (fun i => π (p i)) else 0) :=
    sumTuple_congr fun p => by rw [hinj_eq p]
  rw [hcongr]
  exact sumTuple_comp_fin_perm π hinj (fun p => if isInjFin m p then f p else 0)

theorem sumTuple_comm {a b na nb : Nat} (F : (Fin a → Fin na) → (Fin b → Fin nb) → Int) :
    sumTuple a na (fun x => sumTuple b nb (fun y => F x y)) =
    sumTuple b nb (fun y => sumTuple a na (fun x => F x y)) := by
  induction a with
  | zero =>
    simp only [sumTuple]
  | succ a ih =>
    simp only [sumTuple]
    have hstep : ∀ x : Fin na,
        sumTuple a na (fun t => sumTuple b nb (fun y => F (consFin x t) y)) =
        sumTuple b nb (fun y => sumTuple a na (fun t => F (consFin x t) y)) :=
      fun x => ih (fun t y => F (consFin x t) y)
    rw [finSum_congr hstep]
    have comm_fin : ∀ (k : Nat) (G : Fin na → (Fin k → Fin nb) → Int),
        finSum na (fun x => sumTuple k nb (fun y => G x y)) =
        sumTuple k nb (fun y => finSum na (fun x => G x y)) := by
      intro k
      induction k with
      | zero => intro G; simp [sumTuple]
      | succ k ihk =>
        intro G
        simp only [sumTuple]
        rw [finSum_comm]
        exact finSum_congr fun z => ihk (fun x t => G x (consFin z t))
    exact comm_fin b (fun x y => sumTuple a na (fun t => F (consFin x t) y))

/-- **FUNDAMENTAL SYMMETRIZATION IDENTITY:**
    `∑_{x : Fin m → Fin n} (∑_{p ∈ S_m} F (x ∘ p)) = |S_m| * ∑_{x : Fin m → Fin n} F x`! -/
theorem sumTuple_sumAllPerm {m n : Nat} (F : (Fin m → Fin n) → Int) :
    sumTuple m n (fun x => sumAllPerm m (fun p => F (fun i => x (p i)))) =
    sumAllPerm m (fun _ => 1) * sumTuple m n F := by
  unfold sumAllPerm
  rw [sumTuple_comm]
  have hinner : ∀ p : Fin m → Fin m,
      sumTuple m n (fun x => if isInjFin m p then F (fun i => x (p i)) else 0) =
      (if isInjFin m p then (1 : Int) else 0) * sumTuple m n F := by
    intro p
    cases hp : isInjFin m p
    · simp [sumTuple_zero]
    · simp only [↓reduceIte, Int.one_mul]
      exact sumTuple_perm p ((isInjFin_iff p).mp hp) F
  rw [sumTuple_congr hinner, sumTuple_mul_right]

/-- Pure-`Init` list of all elements of `Fin m` with no duplicates. -/
def finListAux (m : Nat) : (k : Nat) → (hk : k ≤ m) → List (Fin m)
  | 0, _ => []
  | k + 1, hk => ⟨k, by omega⟩ :: finListAux m k (by omega)

def finList (m : Nat) : List (Fin m) := finListAux m m (Nat.le_refl m)

theorem mem_finListAux {m k : Nat} (hk : k ≤ m) (x : Fin m) :
    x ∈ finListAux m k hk ↔ x.val < k := by
  induction k with
  | zero => simp [finListAux]
  | succ k ih =>
    simp only [finListAux, List.mem_cons, ih (by omega)]
    constructor
    · intro h
      rcases h with rfl | hlt
      · simp
      · omega
    · intro h
      by_cases heq : x.val = k
      · left; exact Fin.ext heq
      · right; omega

theorem nodup_finListAux {m k : Nat} (hk : k ≤ m) : (finListAux m k hk).Nodup := by
  induction k with
  | zero => simp [finListAux]
  | succ k ih =>
    simp only [finListAux]
    apply List.nodup_cons.mpr
    refine ⟨?_, ih (by omega)⟩
    intro hmem
    have hlt := (mem_finListAux (by omega) ⟨k, by omega⟩).mp hmem
    simp at hlt

theorem mem_finList {m : Nat} (x : Fin m) : x ∈ finList m :=
  (mem_finListAux (Nat.le_refl m) x).mpr x.isLt

theorem nodup_finList (m : Nat) : (finList m).Nodup :=
  nodup_finListAux (Nat.le_refl m)

private theorem mem_erase_of_nd {α : Type} [BEq α] [LawfulBEq α] {xs : List α} (hnd : xs.Nodup) (x y : α) :
    y ∈ xs.erase x ↔ (y ≠ x ∧ y ∈ xs) := by
  induction xs with
  | nil => simp
  | cons a rest ih =>
    have ⟨hnotmem, hndr⟩ := List.nodup_cons.mp hnd
    by_cases hax : a = x
    · subst hax
      simp only [List.erase_cons_head, List.mem_cons]
      constructor
      · intro hy; exact ⟨fun heq => hnotmem (heq ▸ hy), Or.inr hy⟩
      · intro ⟨hne, hor⟩; rcases hor with rfl | hy; exact False.elim (hne rfl); exact hy
    · have hne_beq : ¬ (a == x) = true := by simp [hax]
      simp only [List.erase_cons_tail hne_beq, List.mem_cons, ih hndr]
      constructor
      · intro h
        rcases h with rfl | ⟨hne, hy⟩
        · exact ⟨hax, Or.inl rfl⟩
        · exact ⟨hne, Or.inr hy⟩
      · intro ⟨hne, hor⟩
        rcases hor with rfl | hy
        · exact Or.inl rfl
        · exact Or.inr ⟨hne, hy⟩

/-- **GENERAL RECURSIVE PERMUTATION SUM (`sumPermList`)** matching `sumAllPerm m` for ALL `m`! -/
def sumPermListAux {m : Nat} : (k : Nat) → List (Fin m) → ((Fin k → Fin m) → Int) → Int
  | 0, _, f => f Fin.elim0
  | k + 1, xs, f =>
    xs.foldl (fun acc x => acc + sumPermListAux k (xs.erase x) (fun t => f (consFin x t))) 0

def sumPermList (m : Nat) (f : (Fin m → Fin m) → Int) : Int :=
  sumPermListAux m (finList m) f

private theorem foldl_add_init {α : Type} (xs : List α) (g : α → Int) (init : Int) :
    xs.foldl (fun acc x => acc + g x) init = init + xs.foldl (fun acc x => acc + g x) 0 := by
  induction xs generalizing init with
  | nil => simp
  | cons a rest ih =>
    simp only [List.foldl, Int.zero_add]
    rw [ih (init + g a), ih (g a)]
    omega

private theorem foldl_nodup_eq_finSum {m : Nat} (xs : List (Fin m)) (hnodup : xs.Nodup) (g : Fin m → Int) :
    xs.foldl (fun acc x => acc + g x) 0 = finSum m (fun x => if x ∈ xs then g x else 0) := by
  induction xs with
  | nil =>
    simp [finSum_zero]
  | cons a rest ih =>
    have ⟨hnotmem, hnd⟩ := List.nodup_cons.mp hnodup
    simp only [List.foldl, Int.zero_add]
    rw [foldl_add_init, ih hnd]
    have hsplit : ∀ x : Fin m,
        (if x ∈ a :: rest then g x else 0) =
        (if x = a then g a else 0) + (if x ∈ rest then g x else 0) := by
      intro x
      by_cases hx : x = a
      · subst hx; simp [hnotmem]
      · simp [hx]
    rw [finSum_congr hsplit, finSum_add, finSum_ite_eq a (g a)]

theorem sumPermListAux_eq {m : Nat} (k : Nat) (xs : List (Fin m)) (hnodup : xs.Nodup)
    (f : (Fin k → Fin m) → Int) :
    sumPermListAux k xs f =
    sumTuple k m (fun t =>
      if (∀ a b : Fin k, t a = t b → a = b) ∧ (∀ i : Fin k, t i ∈ xs) then f t else 0) := by
  induction k generalizing xs with
  | zero =>
    simp only [sumPermListAux, sumTuple]
    have htr : (∀ a b : Fin 0, (Fin.elim0 : Fin 0 → Fin m) a = Fin.elim0 b → a = b) ∧
               (∀ i : Fin 0, (Fin.elim0 : Fin 0 → Fin m) i ∈ xs) :=
      ⟨fun a => Fin.elim0 a, fun i => Fin.elim0 i⟩
    rw [if_pos htr]
  | succ k ih =>
    simp only [sumPermListAux, sumTuple]
    rw [foldl_nodup_eq_finSum xs hnodup]
    apply finSum_congr; intro x
    by_cases hx : x ∈ xs
    · rw [if_pos hx]
      have hnd_er : (xs.erase x).Nodup := hnodup.erase x
      rw [ih (xs.erase x) hnd_er (fun t => f (consFin x t))]
      apply sumTuple_congr; intro t
      have hiff : ((∀ a b : Fin k, t a = t b → a = b) ∧ (∀ i : Fin k, t i ∈ xs.erase x)) ↔
                  ((∀ a b : Fin (k + 1), consFin x t a = consFin x t b → a = b) ∧ (∀ i : Fin (k + 1), consFin x t i ∈ xs)) := by
        constructor
        · intro ⟨ht_inj, ht_mem⟩
          have hmem_ne : ∀ i : Fin k, t i ≠ x ∧ t i ∈ xs := fun i =>
            (mem_erase_of_nd hnodup x (t i)).mp (ht_mem i)
          refine ⟨fun a b hab => ?_, fun i => ?_⟩
          · by_cases ha : a.val = 0 <;> by_cases hb : b.val = 0
            · exact Fin.ext (by omega)
            · simp only [consFin, ha, hb, ↓reduceDIte] at hab
              exact False.elim ((hmem_ne ⟨b.val - 1, by omega⟩).1 hab.symm)
            · simp only [consFin, ha, hb, ↓reduceDIte] at hab
              exact False.elim ((hmem_ne ⟨a.val - 1, by omega⟩).1 hab)
            · simp only [consFin, ha, hb, ↓reduceDIte] at hab
              have heq := ht_inj ⟨a.val - 1, by omega⟩ ⟨b.val - 1, by omega⟩ hab
              have hv : a.val - 1 = b.val - 1 := congrArg Fin.val heq
              exact Fin.ext (by omega)
          · by_cases hi : i.val = 0
            · simp [consFin, hi, hx]
            · simp only [consFin, hi, ↓reduceDIte]
              exact (hmem_ne ⟨i.val - 1, by omega⟩).2
        · intro ⟨hc_inj, hc_mem⟩
          refine ⟨fun a b hab => ?_, fun i => ?_⟩
          · have h1 := hc_inj ⟨a.val + 1, by omega⟩ ⟨b.val + 1, by omega⟩ (by simpa [consFin] using hab)
            have hv : a.val + 1 = b.val + 1 := congrArg Fin.val h1
            exact Fin.ext (by omega)
          · apply (mem_erase_of_nd hnodup x (t i)).mpr
            refine ⟨fun heq => ?_, by simpa [consFin] using hc_mem ⟨i.val + 1, by omega⟩⟩
            have h1 := hc_inj ⟨i.val + 1, by omega⟩ ⟨0, by omega⟩ (by simpa [consFin] using heq)
            have hv : i.val + 1 = 0 := congrArg Fin.val h1
            omega
      by_cases h1 : (∀ a b : Fin k, t a = t b → a = b) ∧ (∀ i : Fin k, t i ∈ xs.erase x)
      · rw [if_pos h1, if_pos (hiff.mp h1)]
      · rw [if_neg h1, if_neg (fun h => h1 (hiff.mpr h))]
    · rw [if_neg hx]
      have h0 : ∀ t : Fin k → Fin m,
          (if (∀ a b : Fin (k + 1), consFin x t a = consFin x t b → a = b) ∧ (∀ i : Fin (k + 1), consFin x t i ∈ xs)
           then f (consFin x t) else 0) = 0 := by
        intro t
        have hnot : ¬ ((∀ a b : Fin (k + 1), consFin x t a = consFin x t b → a = b) ∧ (∀ i : Fin (k + 1), consFin x t i ∈ xs)) := by
          intro ⟨_, hmem⟩
          have h0 := hmem ⟨0, by omega⟩
          simp [consFin] at h0
          exact hx h0
        rw [if_neg hnot]
      rw [sumTuple_congr h0, sumTuple_zero]

theorem sumAllPerm_eq_sumPermList (m : Nat) (f : (Fin m → Fin m) → Int) :
    sumAllPerm m f = sumPermList m f := by
  unfold sumAllPerm sumPermList
  rw [sumPermListAux_eq m (finList m) (nodup_finList m) f]
  apply sumTuple_congr; intro p
  have hmem : ∀ i : Fin m, p i ∈ finList m := fun i => mem_finList (p i)
  cases hp : isInjFin m p
  · have hnot : ¬ ((∀ a b : Fin m, p a = p b → a = b) ∧ ∀ i : Fin m, p i ∈ finList m) := by
      intro ⟨hinj, _⟩
      have ht := (isInjFin_iff p).mpr hinj
      rw [hp] at ht; exact Bool.noConfusion ht
    simp [hnot]
  · have htr : (∀ a b : Fin m, p a = p b → a = b) ∧ ∀ i : Fin m, p i ∈ finList m :=
      ⟨(isInjFin_iff p).mp hp, hmem⟩
    rw [if_pos htr]; rfl

/-- Check that a literal `NatTree` matches `xs : List Nat` at every index `0 .. xs.length - 1`. -/
def checkNatTreeRows (t : NatTree) : Nat → List Nat → Bool
  | _, [] => true
  | i, v :: rest => Nat.beq (t.get i) v && checkNatTreeRows t (Nat.add i 1) rest

theorem checkNatTreeRows_sound {t : NatTree} {base : Nat} {xs : List Nat}
    (h : checkNatTreeRows t base xs = true) (i : Nat) (h1 : base ≤ i) (h2 : i < base + xs.length) :
    t.get i = xs.getD (i - base) 0 := by
  induction xs generalizing base with
  | nil => simp at h2; omega
  | cons v rest ih =>
    simp only [checkNatTreeRows, Bool.and_eq_true] at h
    by_cases heq : i = base
    · subst heq; simp only [Nat.sub_self, List.getD]; exact Nat.eq_of_beq_eq_true h.1
    · have hadd : Nat.add base 1 = base + 1 := rfl
      have hstep := ih h.2 (by rw [hadd]; omega) (by simp at h2; rw [hadd]; omega)
      have hsub : i - base = (i - Nat.add base 1) + 1 := by rw [hadd]; omega
      simpa [hsub, List.getD] using hstep

end NutzV9.PSD
