/-
  Erdős #128 Pure Lean 4 Certificate: 200× Coset-Collapsed Pure-`PN` LO Evaluator (`F_7`).
  Bridges the ultra-fast coset-collapsed `PN` evaluator (`loModelNeg`) to the exact `Int`
  formulation (`sumAllPerm 7 (loTotalGen ...)`) across all 25 LO policies & all 42 LO PSD blocks!
  ZERO Mathlib, ZERO sorry, ZERO native_decide, ZERO custom axioms!
-/

import NutzV9_Types
import NutzV9_FiniteReduction
import NutzV9_Symmetry
import NutzV9_CanonFast
import NutzV9_PSD
import NutzV9_LoCertData
import NutzV9_LoGram
import NutzV9_LoCoset

namespace NutzV9.LoEval

open NutzV9 NutzV9.Finite NutzV9.Symmetry NutzV9.Fast NutzV9.PSD
open NutzV9.LoCertData NutzV9.LoGram NutzV9.LoCoset

set_option maxHeartbeats 8000000

/-! ### 1. Pure-`PN` & Exact `Int` LO Policy Primitives + Symmetry Lemmas -/

@[inline] def bN (b : Bool) : Nat := if b then 1 else 0

def unifLoInt (xy : Bool) : Int :=
  6250000 * b2i xy - 1316000

@[inline] def unifLoPN (xy : Bool) : PN :=
  if xy then ⟨4934000, 0⟩ else ⟨0, 1316000⟩

theorem unifLoPN_toInt (xy : Bool) : (unifLoPN xy).toInt = unifLoInt xy := by
  cases xy <;> rfl

def exact4s2LoInt (px py xy : Bool) : Int :=
  25000000 * (b2i xy * b2i px * b2i py) - 5264000 * (b2i px * b2i py)

@[inline] def exact4s2LoPN (px py xy : Bool) : PN :=
  if px && py then (if xy then ⟨19736000, 0⟩ else ⟨0, 5264000⟩) else PN.zero

theorem exact4s2LoPN_toInt (px py xy : Bool) :
    (exact4s2LoPN px py xy).toInt = exact4s2LoInt px py xy := by
  cases px <;> cases py <;> cases xy <;> rfl

theorem exact4s2LoInt_sym (px py xy : Bool) :
    exact4s2LoInt px py xy = exact4s2LoInt py px xy := by
  cases px <;> cases py <;> cases xy <;> rfl

def padLoInt (ei : Nat) (px py xy : Bool) : Int :=
  let dx2 : Int := 1 - 2 * b2i px
  let dy2 : Int := 1 - 2 * b2i py
  25000000 * (ei : Int) * (b2i xy * b2i px * b2i py) +
  455 * (25000000 * (dx2 * dy2) + (ei : Int) * (ei : Int) + 5000 * (ei : Int) * (dx2 + dy2)) -
  5264000 * (ei : Int) * (b2i px * b2i py)

@[inline] def padLoPN (ei : Nat) (px py xy : Bool) : PN :=
  let c0 := Nat.mul 455 (Nat.mul ei ei)
  match px, py, xy with
  | false, false, _     => ⟨Nat.add (Nat.add 11375000000 (Nat.mul 4550000 ei)) c0, 0⟩
  | false, true,  _     => ⟨c0, 11375000000⟩
  | true,  false, _     => ⟨c0, 11375000000⟩
  | true,  true,  false => ⟨Nat.add 11375000000 c0, Nat.mul 9814000 ei⟩
  | true,  true,  true  => ⟨Nat.add (Nat.add 11375000000 (Nat.mul 15186000 ei)) c0, 0⟩

private theorem cast_mul_nat (a b : Nat) : ((Nat.mul a b : Nat) : Int) = (a : Int) * (b : Int) :=
  Int.natCast_mul a b

private theorem cast_add_nat (a b : Nat) : ((Nat.add a b : Nat) : Int) = (a : Int) + (b : Int) :=
  Int.natCast_add a b

theorem padLoPN_toInt (ei : Nat) (px py xy : Bool) :
    (padLoPN ei px py xy).toInt = padLoInt ei px py xy := by
  have hc0 : ((Nat.mul 455 (Nat.mul ei ei) : Nat) : Int) = 455 * ((ei : Int) * (ei : Int)) := by
    rw [cast_mul_nat, cast_mul_nat]; rfl
  have hm1 : ((Nat.mul 4550000 ei : Nat) : Int) = 4550000 * (ei : Int) := cast_mul_nat 4550000 ei
  have hm2 : ((Nat.mul 9814000 ei : Nat) : Int) = 9814000 * (ei : Int) := cast_mul_nat 9814000 ei
  have hm3 : ((Nat.mul 15186000 ei : Nat) : Int) = 15186000 * (ei : Int) := cast_mul_nat 15186000 ei
  cases px <;> cases py <;> cases xy <;>
    simp only [padLoPN, padLoInt, PN.toInt, b2i, Bool.false_eq_true, ↓reduceIte,
      Int.mul_zero, Int.zero_mul, Int.mul_one, Int.one_mul, Int.add_zero, Int.zero_add,
      cast_add_nat, hc0, hm1, hm2, hm3] <;>
    omega

theorem padLoInt_sym (ei : Nat) (px py xy : Bool) :
    padLoInt ei px py xy = padLoInt ei py px xy := by
  cases px <;> cases py <;> cases xy <;>
    simp only [padLoInt, b2i, Bool.false_eq_true, ↓reduceIte,
      Int.mul_zero, Int.zero_mul, Int.mul_one, Int.one_mul, Int.add_zero, Int.zero_add] <;>
    omega

def tauLoInt (f1 f2 c1 c2 fx fy lx ly xy : Bool) : Int :=
  let c2v : Int := b2i c1 * b2i c2
  let t1 : Int := 1 - 2 * b2i f1
  let t2 : Int := 1 - 2 * b2i f2
  let ctv : Int := b2i c1 * t2 + b2i c2 * t1
  let t2v : Int := t1 * t2
  let num : Int :=
    if xy then 4 * b2i fx * b2i fy * c2v + (b2i fx * b2i ly + b2i lx * b2i fy) * ctv + b2i lx * b2i ly * t2v
    else 0
  6250000 * num - 1316000 * c2v

@[inline] def tauLoPN (f1 f2 c1 c2 fx fy lx ly xy : Bool) : PN :=
  let c2v := c1 && c2
  let neg0 : Nat := if c2v then 1316000 else 0
  if !xy then ⟨0, neg0⟩
  else
    let p1 : Nat := if fx && fy && c2v then 25000000 else 0
    let cr : Nat := Nat.add (if fx && ly then 1 else 0) (if lx && fy then 1 else 0)
    let ctvP : Nat := Nat.add (if c1 && !f2 then 1 else 0) (if c2 && !f1 then 1 else 0)
    let ctvN : Nat := Nat.add (if c1 && f2 then 1 else 0) (if c2 && f1 then 1 else 0)
    let p2 : Nat := Nat.mul 6250000 (Nat.mul cr ctvP)
    let n2 : Nat := Nat.mul 6250000 (Nat.mul cr ctvN)
    let lxy := lx && ly
    let t2pos := f1 == f2
    let p3 : Nat := if lxy && t2pos then 6250000 else 0
    let n3 : Nat := if lxy && !t2pos then 6250000 else 0
    ⟨Nat.add (Nat.add p1 p2) p3, Nat.add (Nat.add neg0 n2) n3⟩

private theorem tau_xy_true_aux (c2v fxy lxy : Bool) (cr ctvP ctvN : Nat) (t2pos : Bool)
    {ctv t2v : Int}
    (hctv : (ctvP : Int) - (ctvN : Int) = ctv)
    (ht2 : (if t2pos then (1 : Int) else -1) = t2v) :
    let p1 : Nat := if fxy && c2v then 25000000 else 0
    let neg0 : Nat := if c2v then 1316000 else 0
    let p2 : Nat := Nat.mul 6250000 (Nat.mul cr ctvP)
    let n2 : Nat := Nat.mul 6250000 (Nat.mul cr ctvN)
    let p3 : Nat := if lxy && t2pos then 6250000 else 0
    let n3 : Nat := if lxy && !t2pos then 6250000 else 0
    (PN.mk (Nat.add (Nat.add p1 p2) p3) (Nat.add (Nat.add neg0 n2) n3)).toInt =
      6250000 * (4 * b2i fxy * b2i c2v + (cr : Int) * ctv + b2i lxy * t2v) - 1316000 * b2i c2v := by
  dsimp only [PN.toInt]
  rw [cast_add_nat, cast_add_nat, cast_add_nat, cast_add_nat,
      cast_mul_nat, cast_mul_nat, cast_mul_nat, cast_mul_nat]
  have hcr : 6250000 * ((cr : Int) * (ctvP : Int)) - 6250000 * ((cr : Int) * (ctvN : Int)) =
      6250000 * ((cr : Int) * ctv) := by
    rw [← hctv, Int.mul_sub, Int.mul_sub]
  rw [Int.mul_add, Int.mul_add, ← hcr, ← ht2]
  cases c2v <;> cases fxy <;> cases lxy <;> cases t2pos <;>
    simp only [b2i, Bool.and_true, Bool.and_false, Bool.true_and, Bool.false_and,
      Bool.not_true, Bool.not_false, ↓reduceIte, Bool.false_eq_true] <;> omega

theorem tauLoPN_toInt (f1 f2 c1 c2 fx fy lx ly xy : Bool) :
    (tauLoPN f1 f2 c1 c2 fx fy lx ly xy).toInt = tauLoInt f1 f2 c1 c2 fx fy lx ly xy := by
  cases xy
  · cases c1 <;> cases c2 <;> rfl
  · unfold tauLoPN tauLoInt
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    have hc2v : b2i (c1 && c2) = b2i c1 * b2i c2 := by cases c1 <;> cases c2 <;> rfl
    have hfxy : b2i (fx && fy) = b2i fx * b2i fy := by cases fx <;> cases fy <;> rfl
    have hlxy : b2i (lx && ly) = b2i lx * b2i ly := by cases lx <;> cases ly <;> rfl
    have hfxy2 : (fx && fy && (c1 && c2)) = ((fx && fy) && (c1 && c2)) := rfl
    have hcr : ((Nat.add (if fx && ly then 1 else 0) (if lx && fy then 1 else 0) : Nat) : Int) =
        b2i fx * b2i ly + b2i lx * b2i fy := by cases fx <;> cases fy <;> cases lx <;> cases ly <;> rfl
    have hctv : ((Nat.add (if c1 && !f2 then 1 else 0) (if c2 && !f1 then 1 else 0) : Nat) : Int) -
        ((Nat.add (if c1 && f2 then 1 else 0) (if c2 && f1 then 1 else 0) : Nat) : Int) =
        b2i c1 * (1 - 2 * b2i f2) + b2i c2 * (1 - 2 * b2i f1) := by
      cases f1 <;> cases f2 <;> cases c1 <;> cases c2 <;> rfl
    have ht2 : (if (f1 == f2) then (1 : Int) else -1) = (1 - 2 * b2i f1) * (1 - 2 * b2i f2) := by
      cases f1 <;> cases f2 <;> rfl
    have hmain := tau_xy_true_aux (c1 && c2) (fx && fy) (lx && ly)
      (Nat.add (if fx && ly then 1 else 0) (if lx && fy then 1 else 0))
      (Nat.add (if c1 && !f2 then 1 else 0) (if c2 && !f1 then 1 else 0))
      (Nat.add (if c1 && f2 then 1 else 0) (if c2 && f1 then 1 else 0))
      (f1 == f2) hctv ht2
    rw [hfxy2]
    rw [hmain, hc2v, hfxy, hlxy, hcr]
    have hmul : 4 * (b2i fx * b2i fy) * (b2i c1 * b2i c2) = 4 * b2i fx * b2i fy * (b2i c1 * b2i c2) := by
      rw [← Int.mul_assoc 4]
    rw [hmul]

theorem tauLoInt_symA (f1 f2 c1 c2 fx fy lx ly xy : Bool) :
    tauLoInt f1 f2 c1 c2 fx fy lx ly xy = tauLoInt f2 f1 c2 c1 fx fy lx ly xy := by
  unfold tauLoInt
  have h1 : b2i c1 * b2i c2 = b2i c2 * b2i c1 := Int.mul_comm _ _
  have h2 : b2i c1 * (1 - 2 * b2i f2) + b2i c2 * (1 - 2 * b2i f1) =
      b2i c2 * (1 - 2 * b2i f1) + b2i c1 * (1 - 2 * b2i f2) := Int.add_comm _ _
  have h3 : (1 - 2 * b2i f1) * (1 - 2 * b2i f2) = (1 - 2 * b2i f2) * (1 - 2 * b2i f1) := Int.mul_comm _ _
  dsimp only
  rw [h1, h2, h3]

theorem tauLoInt_symXY (f1 f2 c1 c2 fx fy lx ly xy : Bool) :
    tauLoInt f1 f2 c1 c2 fx fy lx ly xy = tauLoInt f1 f2 c1 c2 fy fx ly lx xy := by
  unfold tauLoInt
  have h1 : b2i fx * b2i fy = b2i fy * b2i fx := Int.mul_comm _ _
  have h2 : b2i fx * b2i ly + b2i lx * b2i fy = b2i fy * b2i lx + b2i ly * b2i fx := by
    rw [Int.add_comm, Int.mul_comm (b2i lx) (b2i fy), Int.mul_comm (b2i fx) (b2i ly)]
  have h3 : b2i lx * b2i ly = b2i ly * b2i lx := Int.mul_comm _ _
  dsimp only
  rw [Int.mul_assoc 4 (b2i fx) (b2i fy), Int.mul_assoc 4 (b2i fy) (b2i fx), h1, h2, h3]

/-! ### 2. Single-Lookup `PN` Block Evaluators & Symmetry Soundness from `NutzV9_LoGram` -/

@[inline] def wLoSM (b : Bool) : Bool × Nat :=
  if b then (true, 159) else (false, 91)

theorem wLoSM_toInt (b : Bool) :
    signMagToInt (wLoSM b).1 (wLoSM b).2 = 91 - 250 * b2i b := by
  cases b <;> rfl

@[inline] def wLo2SM (bc bd : Bool) : Bool × Nat :=
  match bc, bd with
  | false, false => (false, 182)
  | true,  true  => (true, 318)
  | _,     _     => (true, 68)

theorem wLo2SM_toInt (bc bd : Bool) :
    signMagToInt (wLo2SM bc bd).1 (wLo2SM bc bd).2 =
      (91 - 250 * b2i bc) + (91 - 250 * b2i bd) := by
  cases bc <;> cases bd <;> rfl

@[inline] def evalBlkPN1 (nf : Nat) (fm : NatTree) (q : PNMatTree) (nrA nrB : Nat) : PN :=
  let a := fm.get nrA
  let c := fm.get nrB
  if Nat.blt a nf && Nat.blt c nf then
    match q.get a c with
    | (true, m)  => ⟨0, m⟩
    | (false, m) => ⟨m, 0⟩
  else PN.zero

theorem evalBlkPN1_toInt (nf : Nat) (fm : NatTree) (q : PNMatTree) (nrA nrB : Nat) :
    (evalBlkPN1 nf fm q nrA nrB).toInt = qAtPN nf q (fm.get nrA) (fm.get nrB) := by
  unfold evalBlkPN1 qAtPN
  by_cases h : (Nat.blt (fm.get nrA) nf && Nat.blt (fm.get nrB) nf) = true
  · simp only [h, ↓reduceIte, PNMatTree.getInt]
    cases hq : q.get (fm.get nrA) (fm.get nrB) with
    | mk s m =>
      cases s <;> simp [PN.toInt, signMagToInt]
  · simp only [h, Bool.false_eq_true, ↓reduceIte, PN.toInt_zero]

@[inline] def evalBlkPNW (nf : Nat) (fm : NatTree) (q : PNMatTree)
    (wNeg : Bool) (wMag : Nat) (nrA nrB : Nat) : PN :=
  let a := fm.get nrA
  let c := fm.get nrB
  if Nat.blt a nf && Nat.blt c nf then
    match q.get a c with
    | (s, m) => if xor wNeg s then ⟨0, Nat.mul wMag m⟩ else ⟨Nat.mul wMag m, 0⟩
  else PN.zero

theorem evalBlkPNW_toInt (nf : Nat) (fm : NatTree) (q : PNMatTree)
    (wNeg : Bool) (wMag : Nat) (nrA nrB : Nat) :
    (evalBlkPNW nf fm q wNeg wMag nrA nrB).toInt =
      signMagToInt wNeg wMag * qAtPN nf q (fm.get nrA) (fm.get nrB) := by
  unfold evalBlkPNW qAtPN
  by_cases h : (Nat.blt (fm.get nrA) nf && Nat.blt (fm.get nrB) nf) = true
  · simp only [h, ↓reduceIte, PNMatTree.getInt]
    cases hq : q.get (fm.get nrA) (fm.get nrB) with
    | mk s m =>
      dsimp only
      have hmul := signMag_mul_eq wNeg s wMag m
      cases hx : xor wNeg s <;>
        simp only [hx, Bool.false_eq_true, ↓reduceIte, PN.toInt, signMagToInt] at hmul ⊢
      · change ((wMag * m : Nat) : Int) - 0 = _; rw [← hmul]; omega
      · change 0 - ((wMag * m : Nat) : Int) = _; rw [← hmul]; omega
  · simp only [h, Bool.false_eq_true, ↓reduceIte, PN.toInt_zero, Int.mul_zero]

/-! ### 3. Flag-Map Symmetry Soundness Lemmas (from `loFM_sym_0..7`) -/

private theorem checkSym2_sound {k : Nat} {fm : NatTree} (h : checkSym2 k fm = true)
    (rA rB eAB : Nat) (hrA : rA < Nat.pow 2 k) (hrB : rB < Nat.pow 2 k) (he : eAB < 2) :
    fm.get (rA + Nat.pow 2 k * rB + Nat.pow 2 k * Nat.pow 2 k * eAB) =
    fm.get (rB + Nat.pow 2 k * rA + Nat.pow 2 k * Nat.pow 2 k * eAB) := by
  unfold checkSym2 at h; dsimp only at h
  have h1 := (NutzV9.Canon.allLt_iff _ _).mp h rA hrA
  have h2 := (NutzV9.Canon.allLt_iff _ _).mp h1 rB hrB
  have h3 := (NutzV9.Canon.allLt_iff _ _).mp h2 eAB he
  exact Nat.eq_of_beq_eq_true h3

private theorem checkSym3_k0_sound {fm : NatTree} (h : checkSym3_k0 fm = true)
    (e01 e02 e12 : Nat) (h1 : e01 < 2) (h2 : e02 < 2) (h3 : e12 < 2) :
    fm.get (e01 + 2 * e02 + 4 * e12) = fm.get (e01 + 2 * e12 + 4 * e02) ∧
    fm.get (e01 + 2 * e02 + 4 * e12) = fm.get (e02 + 2 * e01 + 4 * e12) := by
  unfold checkSym3_k0 at h
  have a1 := (NutzV9.Canon.allLt_iff _ _).mp h e01 h1
  have a2 := (NutzV9.Canon.allLt_iff _ _).mp a1 e02 h2
  have a3 := (NutzV9.Canon.allLt_iff _ _).mp a2 e12 h3
  rw [Bool.and_eq_true] at a3
  exact ⟨Nat.eq_of_beq_eq_true a3.1, Nat.eq_of_beq_eq_true a3.2⟩

private theorem checkSym3_k1_sound {fm : NatTree} (h : checkSym3_k1 fm = true)
    (r0 r1 r2 e01 e02 e12 : Nat)
    (hr0 : r0 < 2) (hr1 : r1 < 2) (hr2 : r2 < 2)
    (he01 : e01 < 2) (he02 : e02 < 2) (he12 : e12 < 2) :
    fm.get (r0 + 2 * r1 + 4 * r2 + 8 * e01 + 16 * e02 + 32 * e12) =
    fm.get (r1 + 2 * r0 + 4 * r2 + 8 * e01 + 16 * e12 + 32 * e02) ∧
    fm.get (r0 + 2 * r1 + 4 * r2 + 8 * e01 + 16 * e02 + 32 * e12) =
    fm.get (r0 + 2 * r2 + 4 * r1 + 8 * e02 + 16 * e01 + 32 * e12) := by
  unfold checkSym3_k1 at h
  have a1 := (NutzV9.Canon.allLt_iff _ _).mp h r0 hr0
  have a2 := (NutzV9.Canon.allLt_iff _ _).mp a1 r1 hr1
  have a3 := (NutzV9.Canon.allLt_iff _ _).mp a2 r2 hr2
  have a4 := (NutzV9.Canon.allLt_iff _ _).mp a3 e01 he01
  have a5 := (NutzV9.Canon.allLt_iff _ _).mp a4 e02 he02
  have a6 := (NutzV9.Canon.allLt_iff _ _).mp a5 e12 he12
  rw [Bool.and_eq_true] at a6
  exact ⟨Nat.eq_of_beq_eq_true a6.1, Nat.eq_of_beq_eq_true a6.2⟩

private theorem bN_lt2 (b : Bool) : bN b < 2 := by cases b <;> decide

/-! ### 4. Mask Helpers (`nr03`, `nr13`, `nr12`, `nr22`, `nr32`, `nr31`, `nr41`, `nr51`, `mk3`, `mk4`, `mk5`) -/

@[inline] def nr03 {α : Type} (E : α → α → Bool) (a0 a1 a2 : α) : Nat :=
  bN (E a0 a1) + 2 * bN (E a0 a2) + 4 * bN (E a1 a2)

@[inline] def nr13 {α : Type} (E : α → α → Bool) (r0 a0 a1 a2 : α) : Nat :=
  bN (E r0 a0) + 2 * bN (E r0 a1) + 4 * bN (E r0 a2) +
  8 * bN (E a0 a1) + 16 * bN (E a0 a2) + 32 * bN (E a1 a2)

@[inline] def nr12 {α : Type} (E : α → α → Bool) (r0 a0 a1 : α) : Nat :=
  bN (E r0 a0) + 2 * bN (E r0 a1) + 4 * bN (E a0 a1)

@[inline] def nr22 {α : Type} (E : α → α → Bool) (r0 r1 a0 a1 : α) : Nat :=
  (bN (E r0 a0) + 2 * bN (E r1 a0)) + 4 * (bN (E r0 a1) + 2 * bN (E r1 a1)) + 16 * bN (E a0 a1)

@[inline] def nr32 {α : Type} (E : α → α → Bool) (r0 r1 r2 a0 a1 : α) : Nat :=
  (bN (E r0 a0) + 2 * bN (E r1 a0) + 4 * bN (E r2 a0)) +
  8 * (bN (E r0 a1) + 2 * bN (E r1 a1) + 4 * bN (E r2 a1)) +
  64 * bN (E a0 a1)

@[inline] def nr31 {α : Type} (E : α → α → Bool) (r0 r1 r2 a : α) : Nat :=
  bN (E r0 a) + 2 * bN (E r1 a) + 4 * bN (E r2 a)

@[inline] def nr41 {α : Type} (E : α → α → Bool) (r0 r1 r2 r3 a : α) : Nat :=
  bN (E r0 a) + 2 * bN (E r1 a) + 4 * bN (E r2 a) + 8 * bN (E r3 a)

@[inline] def nr51 {α : Type} (E : α → α → Bool) (r0 r1 r2 r3 r4 a : α) : Nat :=
  bN (E r0 a) + 2 * bN (E r1 a) + 4 * bN (E r2 a) + 8 * bN (E r3 a) + 16 * bN (E r4 a)

@[inline] def mk3 {α : Type} (E : α → α → Bool) (r0 r1 r2 : α) : Nat :=
  bN (E r0 r1) + 2 * bN (E r0 r2) + 4 * bN (E r1 r2)

@[inline] def mk4 {α : Type} (E : α → α → Bool) (r0 r1 r2 r3 : α) : Nat :=
  bN (E r0 r1) + 2 * bN (E r0 r2) + 4 * bN (E r0 r3) +
  8 * bN (E r1 r2) + 16 * bN (E r1 r3) + 32 * bN (E r2 r3)

@[inline] def mk5 {α : Type} (E : α → α → Bool) (r0 r1 r2 r3 r4 : α) : Nat :=
  bN (E r0 r1) + 2 * bN (E r0 r2) + 4 * bN (E r0 r3) + 8 * bN (E r0 r4) +
  16 * bN (E r1 r2) + 32 * bN (E r1 r3) + 64 * bN (E r1 r4) +
  128 * bN (E r2 r3) + 256 * bN (E r2 r4) + 512 * bN (E r3 r4)

private theorem fm0_sym12 {α : Type} {E : α → α → Bool} (hE : ∀ u v, E u v = E v u) (a0 a1 a2 : α) :
    loFM_0.get (nr03 E a0 a1 a2) = loFM_0.get (nr03 E a1 a0 a2) := by
  unfold nr03; rw [hE a1 a0]
  exact (checkSym3_k0_sound loFM_sym_0 _ _ _ (bN_lt2 _) (bN_lt2 _) (bN_lt2 _)).1

private theorem fm0_sym23 {α : Type} {E : α → α → Bool} (hE : ∀ u v, E u v = E v u) (a0 a1 a2 : α) :
    loFM_0.get (nr03 E a0 a1 a2) = loFM_0.get (nr03 E a0 a2 a1) := by
  unfold nr03; rw [hE a2 a1]
  exact (checkSym3_k0_sound loFM_sym_0 _ _ _ (bN_lt2 _) (bN_lt2 _) (bN_lt2 _)).2

private theorem fm1_sym12 {α : Type} {E : α → α → Bool} (hE : ∀ u v, E u v = E v u) (r0 a0 a1 a2 : α) :
    loFM_1.get (nr13 E r0 a0 a1 a2) = loFM_1.get (nr13 E r0 a1 a0 a2) := by
  unfold nr13; rw [hE a1 a0]
  exact (checkSym3_k1_sound loFM_sym_1 _ _ _ _ _ _ (bN_lt2 _) (bN_lt2 _) (bN_lt2 _) (bN_lt2 _) (bN_lt2 _) (bN_lt2 _)).1

private theorem fm1_sym23 {α : Type} {E : α → α → Bool} (hE : ∀ u v, E u v = E v u) (r0 a0 a1 a2 : α) :
    loFM_1.get (nr13 E r0 a0 a1 a2) = loFM_1.get (nr13 E r0 a0 a2 a1) := by
  unfold nr13; rw [hE a2 a1]
  exact (checkSym3_k1_sound loFM_sym_1 _ _ _ _ _ _ (bN_lt2 _) (bN_lt2 _) (bN_lt2 _) (bN_lt2 _) (bN_lt2 _) (bN_lt2 _)).2

private theorem fm_sym2_k1 {α : Type} {E : α → α → Bool} (hE : ∀ u v, E u v = E v u)
    {fm : NatTree} (hs : checkSym2 1 fm = true) (r0 a0 a1 : α) :
    fm.get (nr12 E r0 a0 a1) = fm.get (nr12 E r0 a1 a0) := by
  unfold nr12; rw [hE a1 a0]
  exact checkSym2_sound hs (bN (E r0 a0)) (bN (E r0 a1)) (bN (E a0 a1)) (bN_lt2 _) (bN_lt2 _) (bN_lt2 _)

private theorem fm_sym2_k2 {α : Type} {E : α → α → Bool} (hE : ∀ u v, E u v = E v u)
    {fm : NatTree} (hs : checkSym2 2 fm = true) (r0 r1 a0 a1 : α) :
    fm.get (nr22 E r0 r1 a0 a1) = fm.get (nr22 E r0 r1 a1 a0) := by
  unfold nr22; rw [hE a1 a0]
  have hlt : ∀ b1 b2 : Bool, bN b1 + 2 * bN b2 < Nat.pow 2 2 := fun b1 b2 => by cases b1 <;> cases b2 <;> decide
  exact checkSym2_sound hs _ _ _ (hlt _ _) (hlt _ _) (bN_lt2 _)

private theorem fm_sym2_k3 {α : Type} {E : α → α → Bool} (hE : ∀ u v, E u v = E v u)
    {fm : NatTree} (hs : checkSym2 3 fm = true) (r0 r1 r2 a0 a1 : α) :
    fm.get (nr32 E r0 r1 r2 a0 a1) = fm.get (nr32 E r0 r1 r2 a1 a0) := by
  unfold nr32; rw [hE a1 a0]
  have hlt : ∀ b1 b2 b3 : Bool, bN b1 + 2 * bN b2 + 4 * bN b3 < Nat.pow 2 3 :=
    fun b1 b2 b3 => by cases b1 <;> cases b2 <;> cases b3 <;> decide
  exact checkSym2_sound hs _ _ _ (hlt _ _ _) (hlt _ _ _) (bN_lt2 _)

/-! ### 5. Exact `Int` LO Specifications (`loPolSumGen`, `loBlkSumGen`, `loTotalGen`) -/

noncomputable def loUnifGen {α : Type} (E : α → α → Bool) (_p0 _p1 _p2 _p3 _p4 p5 p6 : α) : Int :=
  (4054 : Int) * unifLoInt (E p5 p6)

noncomputable def loK3PolGen {α : Type} (E : α → α → Bool) (r0 r1 r2 a1 a2 x y : α) : Int :=
  let m3 := mk3 E r0 r1 r2
  (if Nat.beq m3 3 then
     (506307407458 : Int) *
       tauLoInt (E r0 a1) (E r0 a2) (!(E r0 a1) && !(E r1 a1)) (!(E r0 a2) && !(E r1 a2))
                (E r0 x) (E r0 y) (!(E r0 x) && !(E r1 x)) (!(E r0 y) && !(E r1 y)) (E x y)
   else 0) +
  (if Nat.beq m3 1 then
     (1074104429 : Int) *
       tauLoInt (E r0 a1) (E r0 a2) (!(E r0 a1) && !(E r1 a1)) (!(E r0 a2) && !(E r1 a2))
                (E r0 x) (E r0 y) (!(E r0 x) && !(E r1 x)) (!(E r0 y) && !(E r1 y)) (E x y)
   else 0)

noncomputable def loK5PolAt {α : Type} (E : α → α → Bool) (r0 r1 r2 r3 r4 x y : α) (m5 : Nat) : Int :=
  let n0x := !(E r0 x); let n0y := !(E r0 y)
  let n1x := !(E r1 x); let n1y := !(E r1 y)
  let n2x := !(E r2 x); let n2y := !(E r2 y)
  let n3x := !(E r3 x); let n3y := !(E r3 y)
  let n4x := !(E r4 x); let n4y := !(E r4 y)
  let xy := E x y
  if Nat.beq m5 0 then
    (1228973 : Int) * exact4s2LoInt n0x n0y xy +
    (38 : Int) * padLoInt 2285 (n0x && n1x) (n0y && n1y) xy
  else if Nat.beq m5 20 then
    let px0312 := !((E r0 x || E r3 x) && (E r1 x || E r2 x))
    let py0312 := !((E r0 y || E r3 y) && (E r1 y || E r2 y))
    (162862 : Int) * padLoInt 643 px0312 py0312 xy +
    ((47846500 : Int) * padLoInt 286 (n0x && n1x) (n0y && n1y) xy +
     (33514257 : Int) * padLoInt 825 px0312 py0312 xy)
  else if Nat.beq m5 21 then
    (155329080 : Int) * padLoInt 267 (n0x && n4x) (n0y && n4y) xy +
    (1793190 : Int) * padLoInt 337 (n2x && n4x) (n2y && n4y) xy
  else if Nat.beq m5 28 then
    let px0312 := !((E r0 x || E r3 x) && (E r1 x || E r2 x))
    let py0312 := !((E r0 y || E r3 y) && (E r1 y || E r2 y))
    (48479733 : Int) * padLoInt 186 (n0x && n1x) (n0y && n1y) xy +
    ((24521653 : Int) * padLoInt 800 px0312 py0312 xy +
     (99503548 : Int) * padLoInt 272 (n1x && n3x) (n1y && n3y) xy)
  else if Nat.beq m5 29 then
    (477353027 : Int) * padLoInt 324 (n1x && n3x) (n1y && n3y) xy
  else if Nat.beq m5 58 then
    let px0413 := !((E r0 x || E r4 x) && (E r1 x || E r3 x))
    let py0413 := !((E r0 y || E r4 y) && (E r1 y || E r3 y))
    (((293221 : Int) * padLoInt 482 (n2x && n3x) (n2y && n3y) xy +
      (27118 : Int) * padLoInt 329 px0413 py0413 xy) +
     ((446232 : Int) * padLoInt 653 px0413 py0413 xy +
      (3204015 : Int) * padLoInt 244 (n0x && n1x) (n0y && n1y) xy)) +
    (((158044581 : Int) * padLoInt 235 (n0x && n3x) (n0y && n3y) xy +
      (53518553 : Int) * padLoInt 280 (n3x && n4x) (n3y && n4y) xy) +
     (((122124790 : Int) * padLoInt 360 (n2x && n3x) (n2y && n3y) xy +
       (101834573 : Int) * padLoInt 771 px0413 py0413 xy) +
      (43591455 : Int) * padLoInt 285 (n0x && n1x) (n0y && n1y) xy))
  else if Nat.beq m5 62 then
    (1261323 : Int) * padLoInt 346 (n0x && n1x) (n0y && n1y) xy
  else if Nat.beq m5 220 then
    (38218863 : Int) * padLoInt 263 (n0x && n1x) (n0y && n1y) xy
  else 0

noncomputable def loK5PolGen {α : Type} (E : α → α → Bool) (r0 r1 r2 r3 r4 x y : α) : Int :=
  loK5PolAt E r0 r1 r2 r3 r4 x y (mk5 E r0 r1 r2 r3 r4)

noncomputable def loPolSumGen {α : Type} (E : α → α → Bool) (p0 p1 p2 p3 p4 p5 p6 : α) : Int :=
  loUnifGen E p0 p1 p2 p3 p4 p5 p6 +
  (loK3PolGen E p0 p1 p2 p3 p4 p5 p6 + loK5PolGen E p0 p1 p2 p3 p4 p5 p6)

noncomputable def loBlk0Gen {α : Type} (E : α → α → Bool) (p0 p1 p2 p3 p4 p5 _p6 : α) : Int :=
  250 * qAtPN 3 loQ_0 (loFM_0.get (nr03 E p0 p1 p2)) (loFM_0.get (nr03 E p3 p4 p5))

noncomputable def loBlk1Gen {α : Type} (E : α → α → Bool) (r0 a0 a1 a2 b0 b1 b2 : α) : Int :=
  250 * qAtPN 12 loQ_1 (loFM_1.get (nr13 E r0 a0 a1 a2)) (loFM_1.get (nr13 E r0 b0 b1 b2))

noncomputable def loBlk2Gen {α : Type} (E : α → α → Bool) (r0 a0 a1 b0 b1 w _u : α) : Int :=
  (91 - 250 * b2i (E r0 w)) * qAtPN 5 loQ_2 (loFM_2.get (nr12 E r0 a0 a1)) (loFM_2.get (nr12 E r0 b0 b1))

noncomputable def loBlk36Gen {α : Type} (E : α → α → Bool) (r0 r1 a0 a1 b0 b1 w : α) : Int :=
  if !(E r0 r1) then
    250 * qAtPN 15 loQ_3 (loFM_3.get (nr22 E r0 r1 a0 a1)) (loFM_3.get (nr22 E r0 r1 b0 b1)) +
    (91 - 250 * b2i (E r0 w)) * qAtPN 15 loQ_4 (loFM_4.get (nr22 E r0 r1 a0 a1)) (loFM_4.get (nr22 E r0 r1 b0 b1))
  else
    250 * qAtPN 10 loQ_5 (loFM_5.get (nr22 E r0 r1 a0 a1)) (loFM_5.get (nr22 E r0 r1 b0 b1)) +
    (91 - 250 * b2i (E r0 w)) * qAtPN 10 loQ_6 (loFM_6.get (nr22 E r0 r1 a0 a1)) (loFM_6.get (nr22 E r0 r1 b0 b1))

noncomputable def loBlk7Gen {α : Type} (E : α → α → Bool) (r0 r1 r2 a0 a1 b0 b1 : α) : Int :=
  if Nat.beq (mk3 E r0 r1 r2) 3 then
    250 * qAtPN 24 loQ_7 (loFM_7.get (nr32 E r0 r1 r2 a0 a1)) (loFM_7.get (nr32 E r0 r1 r2 b0 b1))
  else 0

noncomputable def loBlk813Gen {α : Type} (E : α → α → Bool) (r0 r1 r2 a b w _u : α) : Int :=
  let m3 := mk3 E r0 r1 r2
  let na := nr31 E r0 r1 r2 a
  let nb := nr31 E r0 r1 r2 b
  let wt : Int := 91 - 250 * b2i (E r0 w)
  if Nat.beq m3 0 then
    250 * qAtPN 8 loQ_8 (loFM_8.get na) (loFM_8.get nb) + wt * qAtPN 8 loQ_9 (loFM_9.get na) (loFM_9.get nb)
  else if Nat.beq m3 1 then
    250 * qAtPN 6 loQ_10 (loFM_10.get na) (loFM_10.get nb) + wt * qAtPN 6 loQ_11 (loFM_11.get na) (loFM_11.get nb)
  else if Nat.beq m3 3 then
    250 * qAtPN 5 loQ_12 (loFM_12.get na) (loFM_12.get nb) + wt * qAtPN 5 loQ_13 (loFM_13.get na) (loFM_13.get nb)
  else 0

noncomputable def loBlk1427At {α : Type} (E : α → α → Bool) (r0 r1 r2 r3 a b w : α) (m4 : Nat) : Int :=
  let na := nr41 E r0 r1 r2 r3 a
  let nb := nr41 E r0 r1 r2 r3 b
  let wt : Int := 91 - 250 * b2i (E r0 w)
  if Nat.beq m4 0 then 250 * qAtPN 16 loQ_14 (loFM_14.get na) (loFM_14.get nb) + wt * qAtPN 16 loQ_15 (loFM_15.get na) (loFM_15.get nb)
  else if Nat.beq m4 1 then 250 * qAtPN 12 loQ_16 (loFM_16.get na) (loFM_16.get nb) + wt * qAtPN 12 loQ_17 (loFM_17.get na) (loFM_17.get nb)
  else if Nat.beq m4 3 then 250 * qAtPN 10 loQ_18 (loFM_18.get na) (loFM_18.get nb) + wt * qAtPN 10 loQ_19 (loFM_19.get na) (loFM_19.get nb)
  else if Nat.beq m4 7 then 250 * qAtPN 9 loQ_20 (loFM_20.get na) (loFM_20.get nb) + wt * qAtPN 9 loQ_21 (loFM_21.get na) (loFM_21.get nb)
  else if Nat.beq m4 12 then 250 * qAtPN 9 loQ_22 (loFM_22.get na) (loFM_22.get nb) + wt * qAtPN 9 loQ_23 (loFM_23.get na) (loFM_23.get nb)
  else if Nat.beq m4 13 then 250 * qAtPN 8 loQ_24 (loFM_24.get na) (loFM_24.get nb) + wt * qAtPN 8 loQ_25 (loFM_25.get na) (loFM_25.get nb)
  else if Nat.beq m4 30 then 250 * qAtPN 7 loQ_26 (loFM_26.get na) (loFM_26.get nb) + wt * qAtPN 7 loQ_27 (loFM_27.get na) (loFM_27.get nb)
  else 0

noncomputable def loBlk1427Gen {α : Type} (E : α → α → Bool) (r0 r1 r2 r3 a b w : α) : Int :=
  loBlk1427At E r0 r1 r2 r3 a b w (mk4 E r0 r1 r2 r3)

noncomputable def loBlk2841At {α : Type} (E : α → α → Bool) (r0 r1 r2 r3 r4 x y : α) (m5 : Nat) : Int :=
  let na := nr51 E r0 r1 r2 r3 r4 x
  let nb := nr51 E r0 r1 r2 r3 r4 y
  if Nat.beq m5 0 then qAtPN 32 loQ_28 (loFM_28.get na) (loFM_28.get nb)
  else if Nat.beq m5 1 then qAtPN 24 loQ_29 (loFM_29.get na) (loFM_29.get nb)
  else if Nat.beq m5 3 then qAtPN 20 loQ_30 (loFM_30.get na) (loFM_30.get nb)
  else if Nat.beq m5 7 then qAtPN 18 loQ_31 (loFM_31.get na) (loFM_31.get nb)
  else if Nat.beq m5 15 then qAtPN 17 loQ_32 (loFM_32.get na) (loFM_32.get nb)
  else if Nat.beq m5 20 then qAtPN 18 loQ_33 (loFM_33.get na) (loFM_33.get nb)
  else if Nat.beq m5 21 then qAtPN 16 loQ_34 (loFM_34.get na) (loFM_34.get nb)
  else if Nat.beq m5 28 then qAtPN 15 loQ_35 (loFM_35.get na) (loFM_35.get nb)
  else if Nat.beq m5 29 then qAtPN 14 loQ_36 (loFM_36.get na) (loFM_36.get nb)
  else if Nat.beq m5 54 then qAtPN 14 loQ_37 (loFM_37.get na) (loFM_37.get nb)
  else if Nat.beq m5 58 then qAtPN 13 loQ_38 (loFM_38.get na) (loFM_38.get nb)
  else if Nat.beq m5 62 then qAtPN 12 loQ_39 (loFM_39.get na) (loFM_39.get nb)
  else if Nat.beq m5 126 then qAtPN 11 loQ_40 (loFM_40.get na) (loFM_40.get nb)
  else if Nat.beq m5 220 then qAtPN 11 loQ_41 (loFM_41.get na) (loFM_41.get nb)
  else 0

noncomputable def loBlk2841Gen {α : Type} (E : α → α → Bool) (r0 r1 r2 r3 r4 x y : α) : Int :=
  250 * loBlk2841At E r0 r1 r2 r3 r4 x y (mk5 E r0 r1 r2 r3 r4)

noncomputable def loBlkSumGen {α : Type} (E : α → α → Bool) (p0 p1 p2 p3 p4 p5 p6 : α) : Int :=
  (loBlk0Gen E p0 p1 p2 p3 p4 p5 p6 + loBlk1Gen E p0 p1 p2 p3 p4 p5 p6) +
  ((loBlk2Gen E p0 p1 p2 p3 p4 p5 p6 + loBlk36Gen E p0 p1 p2 p3 p4 p5 p6) +
   ((loBlk7Gen E p0 p1 p2 p3 p4 p5 p6 + loBlk813Gen E p0 p1 p2 p3 p4 p5 p6) +
    (loBlk1427Gen E p0 p1 p2 p3 p4 p5 p6 + loBlk2841Gen E p0 p1 p2 p3 p4 p5 p6)))

noncomputable def loTotalGen {α : Type} (E : α → α → Bool) (p0 p1 p2 p3 p4 p5 p6 : α) : Int :=
  loPolSumGen E p0 p1 p2 p3 p4 p5 p6 + 200000 * loBlkSumGen E p0 p1 p2 p3 p4 p5 p6

/-! ### 6. Universal `peel1PN` Permutation-Tree Engine & List Helpers -/

def v7All : List V7 := [.v6, .v5, .v4, .v3, .v2, .v1, .v0]

theorem v7All_eq : v7All = (finList 7).map fin7ToV7 := rfl

@[inline] def peel1PN (xs : List V7) (cont : V7 → List V7 → PN) : PN :=
  xs.foldl (fun acc x => acc.add (cont x (xs.erase x))) PN.zero

private theorem erase_map_v7 (xs : List (Fin 7)) (x : Fin 7) :
    (xs.map fin7ToV7).erase (fin7ToV7 x) = (xs.erase x).map fin7ToV7 := by
  induction xs with
  | nil => rfl
  | cons y ys ih =>
    by_cases hy : y = x
    · subst hy; simp
    · have hne1 : ¬ (y == x) = true := by simp [hy]
      have hne2 : ¬ (fin7ToV7 y == fin7ToV7 x) = true := by
        intro heq
        have hv : fin7ToV7 y = fin7ToV7 x := eq_of_beq heq
        have hxy := congrArg v7ToFin7 hv
        rw [v7ToFin7_fin7ToV7, v7ToFin7_fin7ToV7] at hxy
        exact hy hxy
      simp [List.erase_cons_tail hne1, List.erase_cons_tail hne2, ih]

private theorem foldl_add_pn_toInt {α : Type} (l : List α) (f : α → PN) (init : PN) :
    (l.foldl (fun acc x => acc.add (f x)) init).toInt =
      l.foldl (fun acc x => acc + (f x).toInt) init.toInt := by
  induction l generalizing init with
  | nil => rfl
  | cons a as ih => simp only [List.foldl]; rw [ih (init.add (f a)), PN.toInt_add]

private theorem foldl_int_congr {α : Type} (l : List α) (f g : α → Int) (init : Int)
    (h : ∀ x ∈ l, f x = g x) :
    l.foldl (fun acc x => acc + f x) init = l.foldl (fun acc x => acc + g x) init := by
  induction l generalizing init with
  | nil => rfl
  | cons a as ih =>
    simp only [List.foldl]
    rw [h a List.mem_cons_self]
    exact ih (init + g a) (fun x hx => h x (List.mem_cons_of_mem a hx))

private theorem foldl_map_int {α β : Type} (l : List α) (m : α → β) (f : β → Int) (init : Int) :
    (l.map m).foldl (fun acc b => acc + f b) init = l.foldl (fun acc a => acc + f (m a)) init := by
  induction l generalizing init with
  | nil => rfl
  | cons a as ih => simp only [List.map, List.foldl]; exact ih (init + f (m a))

private theorem foldl_int_mul_left {α : Type} (c : Int) (l : List α) (f : α → Int) (init : Int) :
    c * l.foldl (fun acc x => acc + f x) init =
      l.foldl (fun acc x => acc + c * f x) (c * init) := by
  induction l generalizing init with
  | nil => rfl
  | cons a as ih => simp only [List.foldl]; rw [ih (init + f a), Int.mul_add]

private theorem nodup_erase {α : Type} [BEq α] [LawfulBEq α] {xs : List α} (hnd : xs.Nodup) (x : α) :
    (xs.erase x).Nodup := by
  induction xs with
  | nil => exact hnd
  | cons a as ih =>
    rw [List.nodup_cons] at hnd
    by_cases hax : a = x
    · subst hax; simp [hnd.2]
    · have hne : ¬ (a == x) = true := by simp [hax]
      rw [List.erase_cons_tail hne, List.nodup_cons]
      exact ⟨fun hmem => hnd.1 (List.mem_of_mem_erase hmem), ih hnd.2⟩

private theorem length_erase_mem {α : Type} [BEq α] [LawfulBEq α] {xs : List α} {x : α} (hx : x ∈ xs) :
    (xs.erase x).length + 1 = xs.length := by
  induction xs with
  | nil => cases hx
  | cons a as ih =>
    by_cases hax : a = x
    · subst hax; simp
    · have hne : ¬ (a == x) = true := by simp [hax]
      rw [List.erase_cons_tail hne]
      rcases List.mem_cons.mp hx with rfl | hmem
      · exact absurd rfl hax
      · have h := ih hmem; simp; omega

private theorem peel1PN_toInt_scale {k : Nat} (c : Int) (xs : List (Fin 7)) (contPN : V7 → List V7 → PN)
    (g : (Fin (k + 1) → Fin 7) → Int)
    (hcont : ∀ x ∈ xs, c * (contPN (fin7ToV7 x) ((xs.erase x).map fin7ToV7)).toInt =
        sumPermListAux k (xs.erase x) (fun t => g (consFin x t))) :
    c * (peel1PN (xs.map fin7ToV7) contPN).toInt = sumPermListAux (k + 1) xs g := by
  unfold peel1PN
  rw [foldl_add_pn_toInt, PN.toInt_zero, foldl_map_int, foldl_int_mul_left, Int.mul_zero, sumPermListAux_succ]
  apply foldl_int_congr
  intro x hx
  rw [erase_map_v7 xs x]
  exact hcont x hx

private theorem list_eq_2 {α : Type} {xs : List α} (h : xs.length = 2) :
    ∃ a b, xs = [a, b] := by
  cases xs with | nil => simp at h | cons a t1 =>
  cases t1 with | nil => simp at h | cons b t2 =>
  cases t2 with | cons _ _ => simp at h | nil => exact ⟨a, b, rfl⟩

private theorem list_eq_3 {α : Type} {xs : List α} (h : xs.length = 3) :
    ∃ a b c, xs = [a, b, c] := by
  cases xs with | nil => simp at h | cons a t1 =>
  cases t1 with | nil => simp at h | cons b t2 =>
  cases t2 with | nil => simp at h | cons c t3 =>
  cases t3 with | cons _ _ => simp at h | nil => exact ⟨a, b, c, rfl⟩

private theorem list_eq_4 {α : Type} {xs : List α} (h : xs.length = 4) :
    ∃ a b c d, xs = [a, b, c, d] := by
  cases xs with | nil => simp at h | cons a t1 =>
  cases t1 with | nil => simp at h | cons b t2 =>
  cases t2 with | nil => simp at h | cons c t3 =>
  cases t3 with | nil => simp at h | cons d t4 =>
  cases t4 with | cons _ _ => simp at h | nil => exact ⟨a, b, c, d, rfl⟩

private theorem list_eq_5 {α : Type} {xs : List α} (h : xs.length = 5) :
    ∃ a b c d e, xs = [a, b, c, d, e] := by
  cases xs with | nil => simp at h | cons a t1 =>
  cases t1 with | nil => simp at h | cons b t2 =>
  cases t2 with | nil => simp at h | cons c t3 =>
  cases t3 with | nil => simp at h | cons d t4 =>
  cases t4 with | nil => simp at h | cons e t5 =>
  cases t5 with | cons _ _ => simp at h | nil => exact ⟨a, b, c, d, e, rfl⟩

private theorem list_eq_6 {α : Type} {xs : List α} (h : xs.length = 6) :
    ∃ a b c d e f, xs = [a, b, c, d, e, f] := by
  cases xs with | nil => simp at h | cons a t1 =>
  cases t1 with | nil => simp at h | cons b t2 =>
  cases t2 with | nil => simp at h | cons c t3 =>
  cases t3 with | nil => simp at h | cons d t4 =>
  cases t4 with | nil => simp at h | cons e t5 =>
  cases t5 with | nil => simp at h | cons f t6 =>
  cases t6 with | cons _ _ => simp at h | nil => exact ⟨a, b, c, d, e, f, rfl⟩

private theorem sumAllPerm_add {m : Nat} (f g : (Fin m → Fin m) → Int) :
    sumAllPerm m (fun p => f p + g p) = sumAllPerm m f + sumAllPerm m g := by
  rw [sumAllPerm_eq_sumPermList, sumAllPerm_eq_sumPermList, sumAllPerm_eq_sumPermList]
  exact sumPermListAux_add (finList m) (nodup_finList m) f g

private theorem sumAllPerm_mul_left {m : Nat} (c : Int) (f : (Fin m → Fin m) → Int) :
    sumAllPerm m (fun p => c * f p) = c * sumAllPerm m f := by
  rw [sumAllPerm_eq_sumPermList, sumAllPerm_eq_sumPermList]
  exact sumPermListAux_mul_left (finList m) (nodup_finList m) c f

private theorem g7_ed_sym (g : G7) (u v : V7) : g.ed u v = g.ed v u := by
  cases u <;> cases v <;> rfl

private theorem g7_ed_fin_sym (g : G7) (i j : Fin 7) :
    g.ed (fin7ToV7 i) (fin7ToV7 j) = g.ed (fin7ToV7 j) (fin7ToV7 i) :=
  g7_ed_sym g (fin7ToV7 i) (fin7ToV7 j)

private theorem fin7_inj_check (σ : Fin 7 → Fin 7)
    (h : (finList 7).all (fun a => (finList 7).all (fun b => !(σ a == σ b) || (a == b))) = true) :
    ∀ a b : Fin 7, σ a = σ b → a = b := by
  intro a b hab
  have ha := List.all_eq_true.mp h a (mem_finList a)
  have hb := List.all_eq_true.mp ha b (mem_finList b)
  rw [Bool.or_eq_true] at hb
  rcases hb with hne | heq
  · simp [hab] at hne
  · exact eq_of_beq heq

private theorem beq_false_of_lt {a b : Nat} (h : b < a) : Nat.beq a b = false := by
  cases hb : Nat.beq a b
  · rfl
  · exfalso; have := Nat.eq_of_beq_eq_true hb; omega

private theorem mul_assoc_int (a b c : Int) : (a * b) * c = a * (b * c) := Int.mul_assoc a b c

private theorem ite_congr_eq {α : Type} {c : Bool} {a b a' b' : α} (h1 : a = a') (h2 : b = b') :
    (if c then a else b) = (if c then a' else b') := by
  cases c <;> simp [h1, h2]

private theorem ite_pn_toInt {c : Bool} {p q : PN} {x y : Int}
    (h1 : p.toInt = x) (h2 : q.toInt = y) :
    (if c then p else q).toInt = (if c then x else y) := by
  cases c <;> simp [h1, h2]

private theorem mk4_ge32 {a b c d e : Nat} : 32 ≤ a + 2 * b + 4 * c + 8 * d + 16 * e + 32 * 1 := by omega

private theorem mk5_ge256_a {a b c d e f g h i : Nat} :
    256 ≤ a + 2 * b + 4 * c + 8 * d + 16 * e + 32 * f + 64 * g + 128 * h + 256 * 1 + 512 * i := by omega

private theorem mk5_ge256_b {a b c d e f g h i : Nat} :
    256 ≤ a + 2 * b + 4 * c + 8 * d + 16 * e + 32 * f + 64 * g + 128 * h + 256 * i + 512 * 1 := by omega

private theorem add_eq_of_eq {a b c d : Int} (h1 : a = c) (h2 : b = d) : a + b = c + d := by
  rw [h1, h2]

private theorem mul_eq_of_eq (k : Int) {a b : Int} (h : a = b) : k * a = k * b := by
  rw [h]

private theorem qAtPN_congr_left {nf : Nat} {q : PNMatTree} {i1 i2 j : Nat} (h : i1 = i2) :
    qAtPN nf q i1 j = qAtPN nf q i2 j := by rw [h]

private theorem qAtPN_congr_right {nf : Nat} {q : PNMatTree} {i j1 j2 : Nat} (h : j1 = j2) :
    qAtPN nf q i j1 = qAtPN nf q i j2 := by rw [h]

private theorem qAtPN_sym_nf {b : BlkCert} {q : PNMatTree} (hchk : checkGramBlock b q = true)
    (nf : Nat) (hnf : b.nFlags = nf) (a c : Nat) :
    qAtPN nf q a c = qAtPN nf q c a := by
  rw [← hnf]; exact qAtPN_sym hchk a c

private theorem eq_spl_of_fun {m k : Nat} {xs : List (Fin m)} {lhs rhs : Int}
    {f g : (Fin k → Fin m) → Int}
    (hspl : sumPermListAux k xs g = rhs)
    (hfg : ∀ t, f t = g t)
    (hlhs : lhs = rhs) :
    lhs = sumPermListAux k xs f := by
  have : f = g := funext hfg
  rw [this, hspl]; exact hlhs

/-! ### 7. The 6 Ultra-Fast Coset-Collapsed Pure-`PN` Evaluators & Exact Bridges -/

/-! #### 7.1 `UniformHalf` (`42` ops, 120× collapse!) -/

def loUnifPN (g : G7) : PN :=
  (peel1PN v7All fun x r1 =>
    peel1PN r1 fun y _ => unifLoPN (g.ed x y)).scaleNat 486480

theorem loUnifPN_toInt (g : G7) :
    (loUnifPN g).toInt =
      sumAllPerm 7 (fun p => loUnifGen (fun i j => g.ed (fin7ToV7 i) (fin7ToV7 j))
        (p 0) (p 1) (p 2) (p 3) (p 4) (p 5) (p 6)) := by
  let rot : Fin 7 → Fin 7 := fun i =>
    match i.val with
    | 0 => ⟨2, by omega⟩ | 1 => ⟨3, by omega⟩ | 2 => ⟨4, by omega⟩
    | 3 => ⟨5, by omega⟩ | 4 => ⟨6, by omega⟩ | 5 => ⟨0, by omega⟩ | _ => ⟨1, by omega⟩
  have hrot : ∀ a b : Fin 7, rot a = rot b → a = b := fin7_inj_check rot (by decide)
  rw [← sumAllPerm_comp_right rot hrot]
  have hrotEq : (fun p : Fin 7 → Fin 7 =>
      loUnifGen (fun i j => g.ed (fin7ToV7 i) (fin7ToV7 j))
        (p (rot 0)) (p (rot 1)) (p (rot 2)) (p (rot 3)) (p (rot 4)) (p (rot 5)) (p (rot 6))) =
      (fun p => (4054 : Int) * unifLoInt (g.ed (fin7ToV7 (p 0)) (fin7ToV7 (p 1)))) := rfl
  rw [hrotEq, sumAllPerm_mul_left, sumAllPerm_eq_sumPermList 7]
  unfold loUnifPN
  rw [PN.toInt_scaleNat, v7All_eq]
  have hc : ((486480 : Nat) : Int) = (4054 : Int) * 120 := rfl
  rw [hc, mul_assoc_int]
  congr 1
  apply peel1PN_toInt_scale 120 (finList 7)
  intro x hx
  have h6len : ((finList 7).erase x).length = 6 := by have := length_erase_mem hx; change _ + 1 = 7 at this; omega
  have h6nd : ((finList 7).erase x).Nodup := nodup_erase (nodup_finList 7) x
  apply peel1PN_toInt_scale 120 ((finList 7).erase x)
  intro y hy
  have h5len : (((finList 7).erase x).erase y).length = 5 := by have := length_erase_mem hy; omega
  have h5nd : (((finList 7).erase x).erase y).Nodup := nodup_erase h6nd y
  obtain ⟨u0, u1, u2, u3, u4, hEq⟩ := list_eq_5 h5len
  rw [hEq] at h5nd ⊢
  rw [unifLoPN_toInt]
  exact (spl5_const u0 u1 u2 u3 u4 h5nd (unifLoInt (g.ed (fin7ToV7 x) (fin7ToV7 y)))).symm

/-! #### 7.2 `loBlk_0` & `loBlk_1` (`70` ops, 72× collapse via `spl6_sym33`!) -/

@[inline] def evalK01Split (g : G7) (r0 a0 a1 a2 b0 b1 b2 : V7) : PN :=
  (evalBlkPN1 3 loFM_0 loQ_0 (nr03 g.ed a0 a1 a2) (nr03 g.ed b0 b1 b2)).add
  (evalBlkPN1 12 loFM_1 loQ_1 (nr13 g.ed r0 a0 a1 a2) (nr13 g.ed r0 b0 b1 b2))

def loK01Leaf (g : G7) (r0 : V7) : List V7 → PN
  | [u0, u1, u2, u3, u4, u5] =>
    let s := evalK01Split g r0
    ((((s u0 u1 u2 u3 u4 u5).add (s u0 u1 u3 u2 u4 u5)).add
      ((s u0 u1 u4 u2 u3 u5).add (s u0 u1 u5 u2 u3 u4))).add
     (((s u0 u2 u3 u1 u4 u5).add (s u0 u2 u4 u1 u3 u5)).add
      ((s u0 u2 u5 u1 u3 u4).add (s u0 u3 u4 u1 u2 u5)))).add
    ((s u0 u3 u5 u1 u2 u4).add (s u0 u4 u5 u1 u2 u3))
  | _ => PN.zero

def loK01PN (g : G7) : PN :=
  (peel1PN v7All (loK01Leaf g)).scaleNat 18000

private theorem add10_assoc (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 : Int) :
    (((a0 + a1) + (a2 + a3)) + ((a4 + a5) + (a6 + a7))) + (a8 + a9) =
      a0 + a1 + a2 + a3 + a4 + a5 + a6 + a7 + a8 + a9 := by omega

theorem loK01PN_toInt (g : G7) :
    (loK01PN g).toInt =
      sumAllPerm 7 (fun p =>
        loBlk0Gen (fun i j => g.ed (fin7ToV7 i) (fin7ToV7 j)) (p 0) (p 1) (p 2) (p 3) (p 4) (p 5) (p 6) +
        loBlk1Gen (fun i j => g.ed (fin7ToV7 i) (fin7ToV7 j)) (p 0) (p 1) (p 2) (p 3) (p 4) (p 5) (p 6)) := by
  let E : Fin 7 → Fin 7 → Bool := fun i j => g.ed (fin7ToV7 i) (fin7ToV7 j)
  have hEsym : ∀ u v, E u v = E v u := g7_ed_fin_sym g
  let rot0 : Fin 7 → Fin 7 := fun i =>
    match i.val with
    | 0 => ⟨1, by omega⟩ | 1 => ⟨2, by omega⟩ | 2 => ⟨3, by omega⟩
    | 3 => ⟨4, by omega⟩ | 4 => ⟨5, by omega⟩ | 5 => ⟨6, by omega⟩ | _ => ⟨0, by omega⟩
  have hrot0 : ∀ a b : Fin 7, rot0 a = rot0 b → a = b := fin7_inj_check rot0 (by decide)
  rw [sumAllPerm_add, ← sumAllPerm_comp_right rot0 hrot0, ← sumAllPerm_add]
  have hcomb : (fun p : Fin 7 → Fin 7 =>
      loBlk0Gen E (p (rot0 0)) (p (rot0 1)) (p (rot0 2)) (p (rot0 3)) (p (rot0 4)) (p (rot0 5)) (p (rot0 6)) +
      loBlk1Gen E (p 0) (p 1) (p 2) (p 3) (p 4) (p 5) (p 6)) =
      (fun p => 250 * (qAtPN 3 loQ_0 (loFM_0.get (nr03 E (p 1) (p 2) (p 3))) (loFM_0.get (nr03 E (p 4) (p 5) (p 6))) +
                       qAtPN 12 loQ_1 (loFM_1.get (nr13 E (p 0) (p 1) (p 2) (p 3))) (loFM_1.get (nr13 E (p 0) (p 4) (p 5) (p 6))))) := by
    funext p; unfold loBlk0Gen loBlk1Gen; exact (Int.mul_add 250 _ _).symm
  rw [hcomb, sumAllPerm_mul_left, sumAllPerm_eq_sumPermList 7]
  unfold loK01PN
  rw [PN.toInt_scaleNat, v7All_eq]
  have hc : ((18000 : Nat) : Int) = (250 : Int) * 72 := rfl
  rw [hc, mul_assoc_int]
  congr 1
  apply peel1PN_toInt_scale 72 (finList 7)
  intro r0 hr0
  have h6len : ((finList 7).erase r0).length = 6 := by have := length_erase_mem hr0; change _ + 1 = 7 at this; omega
  have h6nd : ((finList 7).erase r0).Nodup := nodup_erase (nodup_finList 7) r0
  obtain ⟨u0, u1, u2, u3, u4, u5, hEq⟩ := list_eq_6 h6len
  rw [hEq] at h6nd ⊢
  let F : Fin 7 → Fin 7 → Fin 7 → Fin 7 → Fin 7 → Fin 7 → Int := fun a0 a1 a2 b0 b1 b2 =>
    qAtPN 3 loQ_0 (loFM_0.get (nr03 E a0 a1 a2)) (loFM_0.get (nr03 E b0 b1 b2)) +
    qAtPN 12 loQ_1 (loFM_1.get (nr13 E r0 a0 a1 a2)) (loFM_1.get (nr13 E r0 b0 b1 b2))
  have ha12 : ∀ a0 a1 a2 b0 b1 b2, F a0 a1 a2 b0 b1 b2 = F a1 a0 a2 b0 b1 b2 := fun a0 a1 a2 b0 b1 b2 => by
    dsimp only [F]; rw [fm0_sym12 hEsym a0 a1 a2, fm1_sym12 hEsym r0 a0 a1 a2]
  have ha23 : ∀ a0 a1 a2 b0 b1 b2, F a0 a1 a2 b0 b1 b2 = F a0 a2 a1 b0 b1 b2 := fun a0 a1 a2 b0 b1 b2 => by
    dsimp only [F]; rw [fm0_sym23 hEsym a0 a1 a2, fm1_sym23 hEsym r0 a0 a1 a2]
  have hb12 : ∀ a0 a1 a2 b0 b1 b2, F a0 a1 a2 b0 b1 b2 = F a0 a1 a2 b1 b0 b2 := fun a0 a1 a2 b0 b1 b2 => by
    dsimp only [F]; rw [fm0_sym12 hEsym b0 b1 b2, fm1_sym12 hEsym r0 b0 b1 b2]
  have hb23 : ∀ a0 a1 a2 b0 b1 b2, F a0 a1 a2 b0 b1 b2 = F a0 a1 a2 b0 b2 b1 := fun a0 a1 a2 b0 b1 b2 => by
    dsimp only [F]; rw [fm0_sym23 hEsym b0 b1 b2, fm1_sym23 hEsym r0 b0 b1 b2]
  have hswap : ∀ a0 a1 a2 b0 b1 b2, F a0 a1 a2 b0 b1 b2 = F b0 b1 b2 a0 a1 a2 := fun a0 a1 a2 b0 b1 b2 => by
    dsimp only [F]
    exact add_eq_of_eq (qAtPN_sym_nf loQ_ok_0 3 rfl _ _) (qAtPN_sym_nf loQ_ok_1 12 rfl _ _)
  have hspl := spl6_sym33 u0 u1 u2 u3 u4 u5 h6nd F ha12 ha23 hb12 hb23 hswap
  apply eq_spl_of_fun hspl (fun _ => rfl)
  congr 1
  dsimp only [List.map, loK01Leaf]
  have hsp : ∀ a0 a1 a2 b0 b1 b2 : Fin 7,
      (evalK01Split g (fin7ToV7 r0) (fin7ToV7 a0) (fin7ToV7 a1) (fin7ToV7 a2) (fin7ToV7 b0) (fin7ToV7 b1) (fin7ToV7 b2)).toInt =
      F a0 a1 a2 b0 b1 b2 := fun a0 a1 a2 b0 b1 b2 => by
    unfold evalK01Split; rw [PN.toInt_add, evalBlkPN1_toInt, evalBlkPN1_toInt]; rfl
  simp only [PN.toInt_add, hsp]
  exact add10_assoc _ _ _ _ _ _ _ _ _ _

/-! #### 7.3 `loBlk_2..6` (`630` ops, 8× collapse via `spl5_sym221`!) -/

@[inline] def evalK2Coset (g : G7) (r0 r1 a0 a1 b0 b1 w : V7) : PN :=
  let ws := wLoSM (g.ed r0 w)
  let b2 := evalBlkPNW 5 loFM_2 loQ_2 ws.1 ws.2 (nr12 g.ed r0 a0 a1) (nr12 g.ed r0 b0 b1)
  let nA := nr22 g.ed r0 r1 a0 a1
  let nB := nr22 g.ed r0 r1 b0 b1
  let b36 :=
    if !(g.ed r0 r1) then
      (evalBlkPNW 15 loFM_3 loQ_3 false 250 nA nB).add
      (evalBlkPNW 15 loFM_4 loQ_4 ws.1 ws.2 nA nB)
    else
      (evalBlkPNW 10 loFM_5 loQ_5 false 250 nA nB).add
      (evalBlkPNW 10 loFM_6 loQ_6 ws.1 ws.2 nA nB)
  b2.add b36

def loK2Leaf (g : G7) (r0 r1 : V7) : List V7 → PN
  | [u0, u1, u2, u3, u4] =>
    let f := evalK2Coset g r0 r1
    let g0 := ((f u1 u2 u3 u4 u0).add (f u1 u3 u2 u4 u0)).add (f u1 u4 u2 u3 u0)
    let g1 := ((f u0 u2 u3 u4 u1).add (f u0 u3 u2 u4 u1)).add (f u0 u4 u2 u3 u1)
    let g2 := ((f u0 u1 u3 u4 u2).add (f u0 u3 u1 u4 u2)).add (f u0 u4 u1 u3 u2)
    let g3 := ((f u0 u1 u2 u4 u3).add (f u0 u2 u1 u4 u3)).add (f u0 u4 u1 u2 u3)
    let g4 := ((f u0 u1 u2 u3 u4).add (f u0 u2 u1 u3 u4)).add (f u0 u3 u1 u2 u4)
    (((g0.add g1).add g2).add g3).add g4
  | _ => PN.zero

def loK2PN (g : G7) : PN :=
  (peel1PN v7All fun r0 rem1 => peel1PN rem1 (loK2Leaf g r0)).scaleNat 8

private theorem evalK2Coset_toInt (g : G7) (r0 r1 a0 a1 b0 b1 w : Fin 7) :
    (evalK2Coset g (fin7ToV7 r0) (fin7ToV7 r1) (fin7ToV7 a0) (fin7ToV7 a1) (fin7ToV7 b0) (fin7ToV7 b1) (fin7ToV7 w)).toInt =
      loBlk2Gen (fun i j => g.ed (fin7ToV7 i) (fin7ToV7 j)) r0 a0 a1 b0 b1 w r1 +
      loBlk36Gen (fun i j => g.ed (fin7ToV7 i) (fin7ToV7 j)) r0 r1 a0 a1 b0 b1 w := by
  have hs250 : signMagToInt false 250 = 250 := rfl
  unfold evalK2Coset loBlk2Gen loBlk36Gen
  dsimp only
  by_cases h01 : g.ed (fin7ToV7 r0) (fin7ToV7 r1) = true
  · simp only [h01, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
      PN.toInt_add, evalBlkPNW_toInt, wLoSM_toInt, hs250]; rfl
  · have h01f : g.ed (fin7ToV7 r0) (fin7ToV7 r1) = false := Bool.eq_false_iff.mpr h01
    simp only [h01f, Bool.not_false, ↓reduceIte,
      PN.toInt_add, evalBlkPNW_toInt, wLoSM_toInt, hs250]; rfl

theorem loK2PN_toInt (g : G7) :
    (loK2PN g).toInt =
      sumAllPerm 7 (fun p =>
        loBlk2Gen (fun i j => g.ed (fin7ToV7 i) (fin7ToV7 j)) (p 0) (p 1) (p 2) (p 3) (p 4) (p 5) (p 6) +
        loBlk36Gen (fun i j => g.ed (fin7ToV7 i) (fin7ToV7 j)) (p 0) (p 1) (p 2) (p 3) (p 4) (p 5) (p 6)) := by
  let E : Fin 7 → Fin 7 → Bool := fun i j => g.ed (fin7ToV7 i) (fin7ToV7 j)
  have hEsym : ∀ u v, E u v = E v u := g7_ed_fin_sym g
  let rot2 : Fin 7 → Fin 7 := fun i =>
    match i.val with
    | 0 => ⟨0, by omega⟩ | 1 => ⟨2, by omega⟩ | 2 => ⟨3, by omega⟩
    | 3 => ⟨4, by omega⟩ | 4 => ⟨5, by omega⟩ | 5 => ⟨6, by omega⟩ | _ => ⟨1, by omega⟩
  have hrot2 : ∀ a b : Fin 7, rot2 a = rot2 b → a = b := fin7_inj_check rot2 (by decide)
  rw [sumAllPerm_add, ← sumAllPerm_comp_right rot2 hrot2, ← sumAllPerm_add, sumAllPerm_eq_sumPermList 7]
  unfold loK2PN
  rw [PN.toInt_scaleNat, v7All_eq]
  change (8 : Int) * _ = _
  apply peel1PN_toInt_scale 8 (finList 7)
  intro r0 hr0
  have h6len : ((finList 7).erase r0).length = 6 := by have := length_erase_mem hr0; change _ + 1 = 7 at this; omega
  have h6nd : ((finList 7).erase r0).Nodup := nodup_erase (nodup_finList 7) r0
  apply peel1PN_toInt_scale 8 ((finList 7).erase r0)
  intro r1 hr1
  have h5len : (((finList 7).erase r0).erase r1).length = 5 := by have := length_erase_mem hr1; omega
  have h5nd : (((finList 7).erase r0).erase r1).Nodup := nodup_erase h6nd r1
  obtain ⟨u0, u1, u2, u3, u4, hEq⟩ := list_eq_5 h5len
  rw [hEq] at h5nd ⊢
  let F : Fin 7 → Fin 7 → Fin 7 → Fin 7 → Fin 7 → Int := fun a0 a1 b0 b1 w =>
    loBlk2Gen E r0 a0 a1 b0 b1 w r1 + loBlk36Gen E r0 r1 a0 a1 b0 b1 w
  have h12 : ∀ a0 a1 b0 b1 w, F a0 a1 b0 b1 w = F a1 a0 b0 b1 w := fun a0 a1 b0 b1 w => by
    dsimp only [F]; unfold loBlk2Gen loBlk36Gen
    apply add_eq_of_eq
    · exact mul_eq_of_eq _ (qAtPN_congr_left (fm_sym2_k1 hEsym loFM_sym_2 r0 a0 a1))
    · cases E r0 r1
      · simp only [Bool.not_false, ↓reduceIte]
        exact add_eq_of_eq
          (mul_eq_of_eq _ (qAtPN_congr_left (fm_sym2_k2 hEsym loFM_sym_3 r0 r1 a0 a1)))
          (mul_eq_of_eq _ (qAtPN_congr_left (fm_sym2_k2 hEsym loFM_sym_4 r0 r1 a0 a1)))
      · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        exact add_eq_of_eq
          (mul_eq_of_eq _ (qAtPN_congr_left (fm_sym2_k2 hEsym loFM_sym_5 r0 r1 a0 a1)))
          (mul_eq_of_eq _ (qAtPN_congr_left (fm_sym2_k2 hEsym loFM_sym_6 r0 r1 a0 a1)))
  have h34 : ∀ a0 a1 b0 b1 w, F a0 a1 b0 b1 w = F a0 a1 b1 b0 w := fun a0 a1 b0 b1 w => by
    dsimp only [F]; unfold loBlk2Gen loBlk36Gen
    apply add_eq_of_eq
    · exact mul_eq_of_eq _ (qAtPN_congr_right (fm_sym2_k1 hEsym loFM_sym_2 r0 b0 b1))
    · cases E r0 r1
      · simp only [Bool.not_false, ↓reduceIte]
        exact add_eq_of_eq
          (mul_eq_of_eq _ (qAtPN_congr_right (fm_sym2_k2 hEsym loFM_sym_3 r0 r1 b0 b1)))
          (mul_eq_of_eq _ (qAtPN_congr_right (fm_sym2_k2 hEsym loFM_sym_4 r0 r1 b0 b1)))
      · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        exact add_eq_of_eq
          (mul_eq_of_eq _ (qAtPN_congr_right (fm_sym2_k2 hEsym loFM_sym_5 r0 r1 b0 b1)))
          (mul_eq_of_eq _ (qAtPN_congr_right (fm_sym2_k2 hEsym loFM_sym_6 r0 r1 b0 b1)))
  have hsw : ∀ a0 a1 b0 b1 w, F a0 a1 b0 b1 w = F b0 b1 a0 a1 w := fun a0 a1 b0 b1 w => by
    dsimp only [F]; unfold loBlk2Gen loBlk36Gen
    apply add_eq_of_eq
    · exact mul_eq_of_eq _ (qAtPN_sym_nf loQ_ok_2 5 rfl _ _)
    · cases E r0 r1
      · simp only [Bool.not_false, ↓reduceIte]
        exact add_eq_of_eq (mul_eq_of_eq _ (qAtPN_sym_nf loQ_ok_3 15 rfl _ _)) (mul_eq_of_eq _ (qAtPN_sym_nf loQ_ok_4 15 rfl _ _))
      · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        exact add_eq_of_eq (mul_eq_of_eq _ (qAtPN_sym_nf loQ_ok_5 10 rfl _ _)) (mul_eq_of_eq _ (qAtPN_sym_nf loQ_ok_6 10 rfl _ _))
  have hspl := spl5_sym221 u0 u1 u2 u3 u4 h5nd F h12 h34 hsw
  apply eq_spl_of_fun hspl (fun _ => rfl)
  congr 1
  dsimp only [List.map, loK2Leaf]
  have hsp : ∀ a0 a1 b0 b1 w : Fin 7,
      (evalK2Coset g (fin7ToV7 r0) (fin7ToV7 r1) (fin7ToV7 a0) (fin7ToV7 a1) (fin7ToV7 b0) (fin7ToV7 b1) (fin7ToV7 w)).toInt =
      F a0 a1 b0 b1 w := fun a0 a1 b0 b1 w => evalK2Coset_toInt g r0 r1 a0 a1 b0 b1 w
  simp only [PN.toInt_add, hsp]

/-! #### 7.4 `k = 3` Policies (`p3`, `p23`) & Blocks (`loBlk_7`, `loBlk_8..13`) -/

@[inline] def evalTauK3 (g : G7) (r0 r1 a1 a2 x y : V7) : PN :=
  let f1 := g.ed r0 a1; let f2 := g.ed r0 a2
  let c1 := !f1 && !(g.ed r1 a1); let c2 := !f2 && !(g.ed r1 a2)
  let fx := g.ed r0 x; let fy := g.ed r0 y
  let lx := !fx && !(g.ed r1 x); let ly := !fy && !(g.ed r1 y)
  tauLoPN f1 f2 c1 c2 fx fy lx ly (g.ed x y)

def loK3PolLeaf (g : G7) (r0 r1 r2 : V7) : List V7 → PN
  | [u0, u1, u2, u3] =>
    let m3 := mk3 g.ed r0 r1 r2
    let th : Nat := if Nat.beq m3 3 then 506307407458 else if Nat.beq m3 1 then 1074104429 else 0
    if Nat.beq th 0 then PN.zero
    else
      let t := evalTauK3 g r0 r1
      let s := ((((t u0 u1 u2 u3).add (t u2 u3 u0 u1)).add ((t u0 u2 u1 u3).add (t u1 u3 u0 u2))).add
                ((t u0 u3 u1 u2).add (t u1 u2 u0 u3)))
      s.scaleNat th
  | _ => PN.zero

def loK3PolPN (g : G7) : PN :=
  (peel1PN v7All fun r0 rem1 =>
    peel1PN rem1 fun r1 rem2 =>
      peel1PN rem2 (loK3PolLeaf g r0 r1)).scaleNat 4

private theorem add6_assoc (a b c d e f : Int) :
    ((a + b) + (c + d)) + (e + f) = a + b + c + d + e + f := by omega

private theorem loK3Pol_scale (a b c d e f t : Int) :
    4 * (t * (((a + b) + (c + d)) + (e + f))) =
      4 * (t * a + t * b + t * c + t * d + t * e + t * f) := by
  rw [add6_assoc, Int.mul_add t, Int.mul_add t, Int.mul_add t, Int.mul_add t, Int.mul_add t]

theorem loK3PolPN_toInt (g : G7) :
    (loK3PolPN g).toInt =
      sumAllPerm 7 (fun p =>
        loK3PolGen (fun i j => g.ed (fin7ToV7 i) (fin7ToV7 j)) (p 0) (p 1) (p 2) (p 3) (p 4) (p 5) (p 6)) := by
  let E : Fin 7 → Fin 7 → Bool := fun i j => g.ed (fin7ToV7 i) (fin7ToV7 j)
  have hEsym : ∀ u v, E u v = E v u := g7_ed_fin_sym g
  rw [sumAllPerm_eq_sumPermList 7]
  unfold loK3PolPN
  rw [PN.toInt_scaleNat, v7All_eq]
  change (4 : Int) * _ = _
  apply peel1PN_toInt_scale 4 (finList 7); intro r0 hr0
  have h6len : ((finList 7).erase r0).length = 6 := by have := length_erase_mem hr0; change _ + 1 = 7 at this; omega
  have h6nd : ((finList 7).erase r0).Nodup := nodup_erase (nodup_finList 7) r0
  apply peel1PN_toInt_scale 4 ((finList 7).erase r0); intro r1 hr1
  have h5len : (((finList 7).erase r0).erase r1).length = 5 := by have := length_erase_mem hr1; omega
  have h5nd : (((finList 7).erase r0).erase r1).Nodup := nodup_erase h6nd r1
  apply peel1PN_toInt_scale 4 (((finList 7).erase r0).erase r1); intro r2 hr2
  have h4len : ((((finList 7).erase r0).erase r1).erase r2).length = 4 := by have := length_erase_mem hr2; omega
  have h4nd : ((((finList 7).erase r0).erase r1).erase r2).Nodup := nodup_erase h5nd r2
  obtain ⟨u0, u1, u2, u3, hEq⟩ := list_eq_4 h4len
  rw [hEq] at h4nd ⊢
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at h4nd
  rcases h4nd with ⟨⟨h01, h02, h03⟩, ⟨h12, h13⟩, h23, _⟩
  let F : Fin 7 → Fin 7 → Fin 7 → Fin 7 → Int := fun a1 a2 x y => loK3PolGen E r0 r1 r2 a1 a2 x y
  have h12s : ∀ a b c d, F a b c d = F b a c d := fun a b c d => by
    dsimp only [F]; unfold loK3PolGen
    rw [tauLoInt_symA (E r0 a) (E r0 b)]
  have h34s : ∀ a b c d, F a b c d = F a b d c := fun a b c d => by
    dsimp only [F]; unfold loK3PolGen
    rw [hEsym d c, tauLoInt_symXY]
  have hspl := spl4_sym2_2 u0 u1 u2 u3 h01 h02 h03 h12 h13 h23 F h12s h34s
  apply eq_spl_of_fun hspl (fun _ => rfl)
  dsimp only [List.map, loK3PolLeaf]
  have hm3 : mk3 g.ed (fin7ToV7 r0) (fin7ToV7 r1) (fin7ToV7 r2) = mk3 E r0 r1 r2 := rfl
  rw [hm3]
  have htau : ∀ a1 a2 x y : Fin 7,
      (evalTauK3 g (fin7ToV7 r0) (fin7ToV7 r1) (fin7ToV7 a1) (fin7ToV7 a2) (fin7ToV7 x) (fin7ToV7 y)).toInt =
      tauLoInt (E r0 a1) (E r0 a2) (!(E r0 a1) && !(E r1 a1)) (!(E r0 a2) && !(E r1 a2))
               (E r0 x) (E r0 y) (!(E r0 x) && !(E r1 x)) (!(E r0 y) && !(E r1 y)) (E x y) := fun _ _ _ _ => by
    unfold evalTauK3; exact tauLoPN_toInt _ _ _ _ _ _ _ _ _
  have h00 : Nat.beq 0 0 = true := rfl
  have hne3 : Nat.beq 506307407458 0 = false := rfl
  have hne1 : Nat.beq 1074104429 0 = false := rfl
  by_cases h3 : Nat.beq (mk3 E r0 r1 r2) 3 = true
  · have h1 : Nat.beq (mk3 E r0 r1 r2) 1 = false := by
      have heq := Nat.eq_of_beq_eq_true h3; rw [heq]; rfl
    simp only [h3, h1, hne3, ↓reduceIte, Bool.false_eq_true, PN.toInt_scaleNat, PN.toInt_add, htau, F, loK3PolGen, Int.add_zero]
    exact loK3Pol_scale _ _ _ _ _ _ 506307407458
  · have h3f : Nat.beq (mk3 E r0 r1 r2) 3 = false := by cases hb : Nat.beq (mk3 E r0 r1 r2) 3; rfl; exact absurd hb h3
    by_cases h1 : Nat.beq (mk3 E r0 r1 r2) 1 = true
    · simp only [h3f, h1, hne1, ↓reduceIte, Bool.false_eq_true, PN.toInt_scaleNat, PN.toInt_add, htau, F, loK3PolGen, Int.zero_add]
      exact loK3Pol_scale _ _ _ _ _ _ 1074104429
    · have h1f : Nat.beq (mk3 E r0 r1 r2) 1 = false := by cases hb : Nat.beq (mk3 E r0 r1 r2) 1; rfl; exact absurd hb h1
      simp only [h3f, h1f, h00, Bool.false_eq_true, ↓reduceIte, PN.toInt_zero, F, loK3PolGen, Int.add_zero, Int.mul_zero]

def loBlk7Leaf (g : G7) (r0 r1 r2 : V7) : List V7 → PN
  | [u0, u1, u2, u3] =>
    if Nat.beq (mk3 g.ed r0 r1 r2) 3 then
      let f := fun a0 a1 b0 b1 => evalBlkPN1 24 loFM_7 loQ_7 (nr32 g.ed r0 r1 r2 a0 a1) (nr32 g.ed r0 r1 r2 b0 b1)
      ((f u0 u1 u2 u3).add (f u0 u2 u1 u3)).add (f u0 u3 u1 u2)
    else PN.zero
  | _ => PN.zero

def loBlk7PN (g : G7) : PN :=
  (peel1PN v7All fun r0 rem1 =>
    peel1PN rem1 fun r1 rem2 =>
      peel1PN rem2 (loBlk7Leaf g r0 r1)).scaleNat 2000

theorem loBlk7PN_toInt (g : G7) :
    (loBlk7PN g).toInt =
      sumAllPerm 7 (fun p =>
        loBlk7Gen (fun i j => g.ed (fin7ToV7 i) (fin7ToV7 j)) (p 0) (p 1) (p 2) (p 3) (p 4) (p 5) (p 6)) := by
  let E : Fin 7 → Fin 7 → Bool := fun i j => g.ed (fin7ToV7 i) (fin7ToV7 j)
  have hEsym : ∀ u v, E u v = E v u := g7_ed_fin_sym g
  have hfact : (fun p : Fin 7 → Fin 7 => loBlk7Gen E (p 0) (p 1) (p 2) (p 3) (p 4) (p 5) (p 6)) =
      (fun p => 250 * (if Nat.beq (mk3 E (p 0) (p 1) (p 2)) 3 then
        qAtPN 24 loQ_7 (loFM_7.get (nr32 E (p 0) (p 1) (p 2) (p 3) (p 4))) (loFM_7.get (nr32 E (p 0) (p 1) (p 2) (p 5) (p 6)))
        else 0)) := by
    funext p; unfold loBlk7Gen; split <;> simp
  rw [hfact, sumAllPerm_mul_left, sumAllPerm_eq_sumPermList 7]
  unfold loBlk7PN
  rw [PN.toInt_scaleNat, v7All_eq]
  have hc : ((2000 : Nat) : Int) = (250 : Int) * 8 := rfl
  rw [hc, mul_assoc_int]
  congr 1
  apply peel1PN_toInt_scale 8 (finList 7); intro r0 hr0
  have h6len : ((finList 7).erase r0).length = 6 := by have := length_erase_mem hr0; change _ + 1 = 7 at this; omega
  have h6nd : ((finList 7).erase r0).Nodup := nodup_erase (nodup_finList 7) r0
  apply peel1PN_toInt_scale 8 ((finList 7).erase r0); intro r1 hr1
  have h5len : (((finList 7).erase r0).erase r1).length = 5 := by have := length_erase_mem hr1; omega
  have h5nd : (((finList 7).erase r0).erase r1).Nodup := nodup_erase h6nd r1
  apply peel1PN_toInt_scale 8 (((finList 7).erase r0).erase r1); intro r2 hr2
  have h4len : ((((finList 7).erase r0).erase r1).erase r2).length = 4 := by have := length_erase_mem hr2; omega
  have h4nd : ((((finList 7).erase r0).erase r1).erase r2).Nodup := nodup_erase h5nd r2
  obtain ⟨u0, u1, u2, u3, hEq⟩ := list_eq_4 h4len
  rw [hEq] at h4nd ⊢
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at h4nd
  rcases h4nd with ⟨⟨h01, h02, h03⟩, ⟨h12, h13⟩, h23, _⟩
  let F : Fin 7 → Fin 7 → Fin 7 → Fin 7 → Int := fun a0 a1 b0 b1 =>
    if Nat.beq (mk3 E r0 r1 r2) 3 then
      qAtPN 24 loQ_7 (loFM_7.get (nr32 E r0 r1 r2 a0 a1)) (loFM_7.get (nr32 E r0 r1 r2 b0 b1))
    else 0
  have h12s : ∀ a b c d, F a b c d = F b a c d := fun a b c d => by
    dsimp only [F]; rw [fm_sym2_k3 hEsym loFM_sym_7 r0 r1 r2 a b]
  have h34s : ∀ a b c d, F a b c d = F a b d c := fun a b c d => by
    dsimp only [F]; rw [fm_sym2_k3 hEsym loFM_sym_7 r0 r1 r2 c d]
  have hsw : ∀ a b c d, F a b c d = F c d a b := fun a b c d => by
    dsimp only [F]; exact ite_congr_eq (qAtPN_sym_nf loQ_ok_7 24 rfl _ _) rfl
  have hspl := spl4_sym22 u0 u1 u2 u3 h01 h02 h03 h12 h13 h23 F h12s h34s hsw
  apply eq_spl_of_fun hspl (fun _ => rfl)
  congr 1
  dsimp only [List.map, loBlk7Leaf]
  have hm3 : mk3 g.ed (fin7ToV7 r0) (fin7ToV7 r1) (fin7ToV7 r2) = mk3 E r0 r1 r2 := rfl
  rw [hm3]
  cases h3 : Nat.beq (mk3 E r0 r1 r2) 3 <;>
    simp only [h3, Bool.false_eq_true, ↓reduceIte, PN.toInt_zero, PN.toInt_add, evalBlkPN1_toInt, F] <;> rfl

@[inline] def evalK3Pair (nf : Nat) (fm0 fm1 : NatTree) (q0 q1 : PNMatTree)
    (g : G7) (r0 r1 r2 a b c d : V7) : PN :=
  let na := nr31 g.ed r0 r1 r2 a
  let nb := nr31 g.ed r0 r1 r2 b
  let w2 := wLo2SM (g.ed r0 c) (g.ed r0 d)
  (evalBlkPNW nf fm0 q0 false 500 na nb).add (evalBlkPNW nf fm1 q1 w2.1 w2.2 na nb)

@[inline] def sumK3Pairs (nf : Nat) (fm0 fm1 : NatTree) (q0 q1 : PNMatTree)
    (g : G7) (r0 r1 r2 u0 u1 u2 u3 : V7) : PN :=
  let p := evalK3Pair nf fm0 fm1 q0 q1 g r0 r1 r2
  ((((p u0 u1 u2 u3).add (p u0 u2 u1 u3)).add ((p u0 u3 u1 u2).add (p u1 u2 u0 u3))).add
   ((p u1 u3 u0 u2).add (p u2 u3 u0 u1)))

def loBlk813Leaf (g : G7) (r0 r1 r2 : V7) : List V7 → PN
  | [u0, u1, u2, u3] =>
    let m3 := mk3 g.ed r0 r1 r2
    if Nat.beq m3 0 then sumK3Pairs 8 loFM_8 loFM_9 loQ_8 loQ_9 g r0 r1 r2 u0 u1 u2 u3
    else if Nat.beq m3 1 then sumK3Pairs 6 loFM_10 loFM_11 loQ_10 loQ_11 g r0 r1 r2 u0 u1 u2 u3
    else if Nat.beq m3 3 then sumK3Pairs 5 loFM_12 loFM_13 loQ_12 loQ_13 g r0 r1 r2 u0 u1 u2 u3
    else PN.zero
  | _ => PN.zero

def loBlk813PN (g : G7) : PN :=
  (peel1PN v7All fun r0 rem1 =>
    peel1PN rem1 fun r1 rem2 =>
      peel1PN rem2 (loBlk813Leaf g r0 r1)).scaleNat 2

private theorem k3pair_collapse (q0 q1 w1 w2 : Int) :
    500 * q0 + (w1 + w2) * q1 = (250 * q0 + w1 * q1) + (250 * q0 + w2 * q1) := by
  rw [Int.add_mul]; omega

private theorem evalK3Pair_toInt (nf : Nat) (fm0 fm1 : NatTree) (q0 q1 : PNMatTree)
    (g : G7) (r0 r1 r2 a b c d : Fin 7) :
    (evalK3Pair nf fm0 fm1 q0 q1 g (fin7ToV7 r0) (fin7ToV7 r1) (fin7ToV7 r2)
        (fin7ToV7 a) (fin7ToV7 b) (fin7ToV7 c) (fin7ToV7 d)).toInt =
      let E : Fin 7 → Fin 7 → Bool := fun i j => g.ed (fin7ToV7 i) (fin7ToV7 j)
      let na := nr31 E r0 r1 r2 a; let nb := nr31 E r0 r1 r2 b
      (250 * qAtPN nf q0 (fm0.get na) (fm0.get nb) + (91 - 250 * b2i (E r0 c)) * qAtPN nf q1 (fm1.get na) (fm1.get nb)) +
      (250 * qAtPN nf q0 (fm0.get na) (fm0.get nb) + (91 - 250 * b2i (E r0 d)) * qAtPN nf q1 (fm1.get na) (fm1.get nb)) := by
  have hs500 : signMagToInt false 500 = 500 := rfl
  unfold evalK3Pair
  simp only [PN.toInt_add, evalBlkPNW_toInt, wLo2SM_toInt, hs500]
  exact k3pair_collapse _ _ _ _

private theorem sumK3Pairs_toInt (nf : Nat) (fm0 fm1 : NatTree) (q0 q1 : PNMatTree)
    (g : G7) (r0 r1 r2 u0 u1 u2 u3 : Fin 7) :
    (sumK3Pairs nf fm0 fm1 q0 q1 g (fin7ToV7 r0) (fin7ToV7 r1) (fin7ToV7 r2)
        (fin7ToV7 u0) (fin7ToV7 u1) (fin7ToV7 u2) (fin7ToV7 u3)).toInt =
      let E : Fin 7 → Fin 7 → Bool := fun i j => g.ed (fin7ToV7 i) (fin7ToV7 j)
      let f : Fin 7 → Fin 7 → Fin 7 → Fin 7 → Int := fun a b w _ =>
        250 * qAtPN nf q0 (fm0.get (nr31 E r0 r1 r2 a)) (fm0.get (nr31 E r0 r1 r2 b)) +
        (91 - 250 * b2i (E r0 w)) * qAtPN nf q1 (fm1.get (nr31 E r0 r1 r2 a)) (fm1.get (nr31 E r0 r1 r2 b))
      (f u0 u1 u2 u3 + f u0 u1 u3 u2) + (f u0 u2 u1 u3 + f u0 u2 u3 u1) +
      (f u0 u3 u1 u2 + f u0 u3 u2 u1) + (f u1 u2 u0 u3 + f u1 u2 u3 u0) +
      (f u1 u3 u0 u2 + f u1 u3 u2 u0) + (f u2 u3 u0 u1 + f u2 u3 u1 u0) := by
  unfold sumK3Pairs
  rw [PN.toInt_add, PN.toInt_add, PN.toInt_add, PN.toInt_add, PN.toInt_add,
      evalK3Pair_toInt, evalK3Pair_toInt, evalK3Pair_toInt,
      evalK3Pair_toInt, evalK3Pair_toInt, evalK3Pair_toInt]
  exact add6_assoc _ _ _ _ _ _

theorem loBlk813PN_toInt (g : G7) :
    (loBlk813PN g).toInt =
      sumAllPerm 7 (fun p =>
        loBlk813Gen (fun i j => g.ed (fin7ToV7 i) (fin7ToV7 j)) (p 0) (p 1) (p 2) (p 3) (p 4) (p 5) (p 6)) := by
  let E : Fin 7 → Fin 7 → Bool := fun i j => g.ed (fin7ToV7 i) (fin7ToV7 j)
  rw [sumAllPerm_eq_sumPermList 7]
  unfold loBlk813PN
  rw [PN.toInt_scaleNat, v7All_eq]
  change (2 : Int) * _ = _
  apply peel1PN_toInt_scale 2 (finList 7); intro r0 hr0
  have h6len : ((finList 7).erase r0).length = 6 := by have := length_erase_mem hr0; change _ + 1 = 7 at this; omega
  have h6nd : ((finList 7).erase r0).Nodup := nodup_erase (nodup_finList 7) r0
  apply peel1PN_toInt_scale 2 ((finList 7).erase r0); intro r1 hr1
  have h5len : (((finList 7).erase r0).erase r1).length = 5 := by have := length_erase_mem hr1; omega
  have h5nd : (((finList 7).erase r0).erase r1).Nodup := nodup_erase h6nd r1
  apply peel1PN_toInt_scale 2 (((finList 7).erase r0).erase r1); intro r2 hr2
  have h4len : ((((finList 7).erase r0).erase r1).erase r2).length = 4 := by have := length_erase_mem hr2; omega
  have h4nd : ((((finList 7).erase r0).erase r1).erase r2).Nodup := nodup_erase h5nd r2
  obtain ⟨u0, u1, u2, u3, hEq⟩ := list_eq_4 h4len
  rw [hEq] at h4nd ⊢
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at h4nd
  rcases h4nd with ⟨⟨h01, h02, h03⟩, ⟨h12, h13⟩, h23, _⟩
  let F : Fin 7 → Fin 7 → Fin 7 → Fin 7 → Int := fun a b w u => loBlk813Gen E r0 r1 r2 a b w u
  have h12s : ∀ a b w u, F a b w u = F b a w u := fun a b w u => by
    dsimp only [F]; unfold loBlk813Gen; dsimp only
    apply ite_congr_eq; · exact add_eq_of_eq (mul_eq_of_eq _ (qAtPN_sym_nf loQ_ok_8 8 rfl _ _)) (mul_eq_of_eq _ (qAtPN_sym_nf loQ_ok_9 8 rfl _ _))
    apply ite_congr_eq; · exact add_eq_of_eq (mul_eq_of_eq _ (qAtPN_sym_nf loQ_ok_10 6 rfl _ _)) (mul_eq_of_eq _ (qAtPN_sym_nf loQ_ok_11 6 rfl _ _))
    apply ite_congr_eq; · exact add_eq_of_eq (mul_eq_of_eq _ (qAtPN_sym_nf loQ_ok_12 5 rfl _ _)) (mul_eq_of_eq _ (qAtPN_sym_nf loQ_ok_13 5 rfl _ _))
    rfl
  have hspl := spl4_sym12 u0 u1 u2 u3 h01 h02 h03 h12 h13 h23 F h12s
  apply eq_spl_of_fun hspl (fun _ => rfl)
  congr 1
  dsimp only [List.map, loBlk813Leaf]
  have hm3 : mk3 g.ed (fin7ToV7 r0) (fin7ToV7 r1) (fin7ToV7 r2) = mk3 E r0 r1 r2 := rfl
  rw [hm3]
  by_cases h0 : Nat.beq (mk3 E r0 r1 r2) 0 = true
  · rw [if_pos h0]
    have hF : ∀ a b w u, F a b w u = 250 * qAtPN 8 loQ_8 (loFM_8.get (nr31 E r0 r1 r2 a)) (loFM_8.get (nr31 E r0 r1 r2 b)) +
        (91 - 250 * b2i (E r0 w)) * qAtPN 8 loQ_9 (loFM_9.get (nr31 E r0 r1 r2 a)) (loFM_9.get (nr31 E r0 r1 r2 b)) :=
      fun a b w u => by dsimp only [F]; unfold loBlk813Gen; dsimp only; rw [if_pos h0]
    rw [hF, hF, hF, hF, hF, hF, hF, hF, hF, hF, hF, hF]
    exact sumK3Pairs_toInt 8 loFM_8 loFM_9 loQ_8 loQ_9 g r0 r1 r2 u0 u1 u2 u3
  · rw [if_neg h0]
    by_cases h1 : Nat.beq (mk3 E r0 r1 r2) 1 = true
    · rw [if_pos h1]
      have hF : ∀ a b w u, F a b w u = 250 * qAtPN 6 loQ_10 (loFM_10.get (nr31 E r0 r1 r2 a)) (loFM_10.get (nr31 E r0 r1 r2 b)) +
          (91 - 250 * b2i (E r0 w)) * qAtPN 6 loQ_11 (loFM_11.get (nr31 E r0 r1 r2 a)) (loFM_11.get (nr31 E r0 r1 r2 b)) :=
        fun a b w u => by dsimp only [F]; unfold loBlk813Gen; dsimp only; rw [if_neg h0, if_pos h1]
      rw [hF, hF, hF, hF, hF, hF, hF, hF, hF, hF, hF, hF]
      exact sumK3Pairs_toInt 6 loFM_10 loFM_11 loQ_10 loQ_11 g r0 r1 r2 u0 u1 u2 u3
    · rw [if_neg h1]
      by_cases h3 : Nat.beq (mk3 E r0 r1 r2) 3 = true
      · rw [if_pos h3]
        have hF : ∀ a b w u, F a b w u = 250 * qAtPN 5 loQ_12 (loFM_12.get (nr31 E r0 r1 r2 a)) (loFM_12.get (nr31 E r0 r1 r2 b)) +
            (91 - 250 * b2i (E r0 w)) * qAtPN 5 loQ_13 (loFM_13.get (nr31 E r0 r1 r2 a)) (loFM_13.get (nr31 E r0 r1 r2 b)) :=
          fun a b w u => by dsimp only [F]; unfold loBlk813Gen; dsimp only; rw [if_neg h0, if_neg h1, if_pos h3]
        rw [hF, hF, hF, hF, hF, hF, hF, hF, hF, hF, hF, hF]
        exact sumK3Pairs_toInt 5 loFM_12 loFM_13 loQ_12 loQ_13 g r0 r1 r2 u0 u1 u2 u3
      · rw [if_neg h3]
        have hF : ∀ a b w u, F a b w u = 0 :=
          fun a b w u => by dsimp only [F]; unfold loBlk813Gen; dsimp only; rw [if_neg h0, if_neg h1, if_neg h3]
        rw [hF, hF, hF, hF, hF, hF, hF, hF, hF, hF, hF, hF]; rfl

/-! #### 7.5 `loBlk_14..27` (`k = 4`, `spl3_sym12` × 2 + `e23` pruning!) -/

@[inline] def evalK4One (nf : Nat) (fm0 fm1 : NatTree) (q0 q1 : PNMatTree)
    (g : G7) (r0 r1 r2 r3 a b w : V7) : PN :=
  let na := nr41 g.ed r0 r1 r2 r3 a
  let nb := nr41 g.ed r0 r1 r2 r3 b
  let ws := wLoSM (g.ed r0 w)
  (evalBlkPNW nf fm0 q0 false 250 na nb).add (evalBlkPNW nf fm1 q1 ws.1 ws.2 na nb)

@[inline] def sumK4Tri (nf : Nat) (fm0 fm1 : NatTree) (q0 q1 : PNMatTree)
    (g : G7) (r0 r1 r2 r3 u0 u1 u2 : V7) : PN :=
  let f := evalK4One nf fm0 fm1 q0 q1 g r0 r1 r2 r3
  ((f u0 u1 u2).add (f u0 u2 u1)).add (f u1 u2 u0)

def loBlk1427Leaf (g : G7) (r0 r1 r2 r3 : V7) : List V7 → PN
  | [u0, u1, u2] =>
    if g.ed r2 r3 then PN.zero
    else
      let m4 := bN (g.ed r0 r1) + 2 * bN (g.ed r0 r2) + 4 * bN (g.ed r0 r3) +
                8 * bN (g.ed r1 r2) + 16 * bN (g.ed r1 r3)
      if Nat.beq m4 0 then sumK4Tri 16 loFM_14 loFM_15 loQ_14 loQ_15 g r0 r1 r2 r3 u0 u1 u2
      else if Nat.beq m4 1 then sumK4Tri 12 loFM_16 loFM_17 loQ_16 loQ_17 g r0 r1 r2 r3 u0 u1 u2
      else if Nat.beq m4 3 then sumK4Tri 10 loFM_18 loFM_19 loQ_18 loQ_19 g r0 r1 r2 r3 u0 u1 u2
      else if Nat.beq m4 7 then sumK4Tri 9 loFM_20 loFM_21 loQ_20 loQ_21 g r0 r1 r2 r3 u0 u1 u2
      else if Nat.beq m4 12 then sumK4Tri 9 loFM_22 loFM_23 loQ_22 loQ_23 g r0 r1 r2 r3 u0 u1 u2
      else if Nat.beq m4 13 then sumK4Tri 8 loFM_24 loFM_25 loQ_24 loQ_25 g r0 r1 r2 r3 u0 u1 u2
      else if Nat.beq m4 30 then sumK4Tri 7 loFM_26 loFM_27 loQ_26 loQ_27 g r0 r1 r2 r3 u0 u1 u2
      else PN.zero
  | _ => PN.zero

def loBlk1427PN (g : G7) : PN :=
  (peel1PN v7All fun r0 rem1 =>
    peel1PN rem1 fun r1 rem2 =>
      peel1PN rem2 fun r2 rem3 =>
        peel1PN rem3 (loBlk1427Leaf g r0 r1 r2)).scaleNat 2

private theorem loBlk1427At_ge32 {α : Type} (E : α → α → Bool) (r0 r1 r2 r3 a b w : α) {m4 : Nat}
    (h : 32 ≤ m4) : loBlk1427At E r0 r1 r2 r3 a b w m4 = 0 := by
  unfold loBlk1427At
  rw [beq_false_of_lt (by omega : 0 < m4), beq_false_of_lt (by omega : 1 < m4),
      beq_false_of_lt (by omega : 3 < m4), beq_false_of_lt (by omega : 7 < m4),
      beq_false_of_lt (by omega : 12 < m4), beq_false_of_lt (by omega : 13 < m4),
      beq_false_of_lt (by omega : 30 < m4)]
  rfl

private theorem evalK4One_toInt (nf : Nat) (fm0 fm1 : NatTree) (q0 q1 : PNMatTree)
    (g : G7) (r0 r1 r2 r3 a b w : Fin 7) :
    (evalK4One nf fm0 fm1 q0 q1 g (fin7ToV7 r0) (fin7ToV7 r1) (fin7ToV7 r2) (fin7ToV7 r3)
        (fin7ToV7 a) (fin7ToV7 b) (fin7ToV7 w)).toInt =
      let E : Fin 7 → Fin 7 → Bool := fun i j => g.ed (fin7ToV7 i) (fin7ToV7 j)
      let na := nr41 E r0 r1 r2 r3 a; let nb := nr41 E r0 r1 r2 r3 b
      250 * qAtPN nf q0 (fm0.get na) (fm0.get nb) + (91 - 250 * b2i (E r0 w)) * qAtPN nf q1 (fm1.get na) (fm1.get nb) := by
  have hs250 : signMagToInt false 250 = 250 := rfl
  unfold evalK4One
  simp only [PN.toInt_add, evalBlkPNW_toInt, wLoSM_toInt, hs250]
  rfl

private theorem sumK4Tri_toInt (nf : Nat) (fm0 fm1 : NatTree) (q0 q1 : PNMatTree)
    (g : G7) (r0 r1 r2 r3 u0 u1 u2 : Fin 7) :
    (sumK4Tri nf fm0 fm1 q0 q1 g (fin7ToV7 r0) (fin7ToV7 r1) (fin7ToV7 r2) (fin7ToV7 r3)
        (fin7ToV7 u0) (fin7ToV7 u1) (fin7ToV7 u2)).toInt =
      let E : Fin 7 → Fin 7 → Bool := fun i j => g.ed (fin7ToV7 i) (fin7ToV7 j)
      let f : Fin 7 → Fin 7 → Fin 7 → Int := fun a b w =>
        250 * qAtPN nf q0 (fm0.get (nr41 E r0 r1 r2 r3 a)) (fm0.get (nr41 E r0 r1 r2 r3 b)) +
        (91 - 250 * b2i (E r0 w)) * qAtPN nf q1 (fm1.get (nr41 E r0 r1 r2 r3 a)) (fm1.get (nr41 E r0 r1 r2 r3 b))
      f u0 u1 u2 + f u0 u2 u1 + f u1 u2 u0 := by
  unfold sumK4Tri
  rw [PN.toInt_add, PN.toInt_add, evalK4One_toInt, evalK4One_toInt, evalK4One_toInt]

theorem loBlk1427PN_toInt (g : G7) :
    (loBlk1427PN g).toInt =
      sumAllPerm 7 (fun p =>
        loBlk1427Gen (fun i j => g.ed (fin7ToV7 i) (fin7ToV7 j)) (p 0) (p 1) (p 2) (p 3) (p 4) (p 5) (p 6)) := by
  let E : Fin 7 → Fin 7 → Bool := fun i j => g.ed (fin7ToV7 i) (fin7ToV7 j)
  rw [sumAllPerm_eq_sumPermList 7]
  unfold loBlk1427PN
  rw [PN.toInt_scaleNat, v7All_eq]
  change (2 : Int) * _ = _
  apply peel1PN_toInt_scale 2 (finList 7); intro r0 hr0
  have h6len : ((finList 7).erase r0).length = 6 := by have := length_erase_mem hr0; change _ + 1 = 7 at this; omega
  have h6nd : ((finList 7).erase r0).Nodup := nodup_erase (nodup_finList 7) r0
  apply peel1PN_toInt_scale 2 ((finList 7).erase r0); intro r1 hr1
  have h5len : (((finList 7).erase r0).erase r1).length = 5 := by have := length_erase_mem hr1; omega
  have h5nd : (((finList 7).erase r0).erase r1).Nodup := nodup_erase h6nd r1
  apply peel1PN_toInt_scale 2 (((finList 7).erase r0).erase r1); intro r2 hr2
  have h4len : ((((finList 7).erase r0).erase r1).erase r2).length = 4 := by have := length_erase_mem hr2; omega
  have h4nd : ((((finList 7).erase r0).erase r1).erase r2).Nodup := nodup_erase h5nd r2
  apply peel1PN_toInt_scale 2 ((((finList 7).erase r0).erase r1).erase r2); intro r3 hr3
  have h3len : (((((finList 7).erase r0).erase r1).erase r2).erase r3).length = 3 := by have := length_erase_mem hr3; omega
  have h3nd : (((((finList 7).erase r0).erase r1).erase r2).erase r3).Nodup := nodup_erase h4nd r3
  obtain ⟨u0, u1, u2, hEq⟩ := list_eq_3 h3len
  rw [hEq] at h3nd ⊢
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at h3nd
  rcases h3nd with ⟨⟨h01, h02⟩, h12, _⟩
  let F : Fin 7 → Fin 7 → Fin 7 → Int := fun a b w => loBlk1427Gen E r0 r1 r2 r3 a b w
  have h12s : ∀ a b w, F a b w = F b a w := fun a b w => by
    dsimp only [F]; unfold loBlk1427Gen loBlk1427At; dsimp only
    apply ite_congr_eq; · exact add_eq_of_eq (mul_eq_of_eq _ (qAtPN_sym_nf loQ_ok_14 16 rfl _ _)) (mul_eq_of_eq _ (qAtPN_sym_nf loQ_ok_15 16 rfl _ _))
    apply ite_congr_eq; · exact add_eq_of_eq (mul_eq_of_eq _ (qAtPN_sym_nf loQ_ok_16 12 rfl _ _)) (mul_eq_of_eq _ (qAtPN_sym_nf loQ_ok_17 12 rfl _ _))
    apply ite_congr_eq; · exact add_eq_of_eq (mul_eq_of_eq _ (qAtPN_sym_nf loQ_ok_18 10 rfl _ _)) (mul_eq_of_eq _ (qAtPN_sym_nf loQ_ok_19 10 rfl _ _))
    apply ite_congr_eq; · exact add_eq_of_eq (mul_eq_of_eq _ (qAtPN_sym_nf loQ_ok_20 9 rfl _ _)) (mul_eq_of_eq _ (qAtPN_sym_nf loQ_ok_21 9 rfl _ _))
    apply ite_congr_eq; · exact add_eq_of_eq (mul_eq_of_eq _ (qAtPN_sym_nf loQ_ok_22 9 rfl _ _)) (mul_eq_of_eq _ (qAtPN_sym_nf loQ_ok_23 9 rfl _ _))
    apply ite_congr_eq; · exact add_eq_of_eq (mul_eq_of_eq _ (qAtPN_sym_nf loQ_ok_24 8 rfl _ _)) (mul_eq_of_eq _ (qAtPN_sym_nf loQ_ok_25 8 rfl _ _))
    apply ite_congr_eq; · exact add_eq_of_eq (mul_eq_of_eq _ (qAtPN_sym_nf loQ_ok_26 7 rfl _ _)) (mul_eq_of_eq _ (qAtPN_sym_nf loQ_ok_27 7 rfl _ _))
    rfl
  have hspl := spl3_sym12 u0 u1 u2 h01 h02 h12 F h12s
  apply eq_spl_of_fun hspl (fun _ => rfl)
  congr 1
  dsimp only [List.map, loBlk1427Leaf]
  cases he23 : g.ed (fin7ToV7 r2) (fin7ToV7 r3)
  · have hm4eq : bN (g.ed (fin7ToV7 r0) (fin7ToV7 r1)) + 2 * bN (g.ed (fin7ToV7 r0) (fin7ToV7 r2)) +
        4 * bN (g.ed (fin7ToV7 r0) (fin7ToV7 r3)) + 8 * bN (g.ed (fin7ToV7 r1) (fin7ToV7 r2)) +
        16 * bN (g.ed (fin7ToV7 r1) (fin7ToV7 r3)) = mk4 E r0 r1 r2 r3 := by
      unfold mk4 E; rw [he23]; simp [bN]
    simp only [Bool.false_eq_true, ↓reduceIte, hm4eq]
    by_cases h0 : Nat.beq (mk4 E r0 r1 r2 r3) 0 = true
    · rw [if_pos h0]
      have hF : ∀ a b w, F a b w = 250 * qAtPN 16 loQ_14 (loFM_14.get (nr41 E r0 r1 r2 r3 a)) (loFM_14.get (nr41 E r0 r1 r2 r3 b)) +
          (91 - 250 * b2i (E r0 w)) * qAtPN 16 loQ_15 (loFM_15.get (nr41 E r0 r1 r2 r3 a)) (loFM_15.get (nr41 E r0 r1 r2 r3 b)) :=
        fun a b w => by dsimp only [F]; unfold loBlk1427Gen loBlk1427At; dsimp only; rw [if_pos h0]
      rw [hF, hF, hF]; exact sumK4Tri_toInt 16 loFM_14 loFM_15 loQ_14 loQ_15 g r0 r1 r2 r3 u0 u1 u2
    · rw [if_neg h0]
      by_cases h1 : Nat.beq (mk4 E r0 r1 r2 r3) 1 = true
      · rw [if_pos h1]
        have hF : ∀ a b w, F a b w = 250 * qAtPN 12 loQ_16 (loFM_16.get (nr41 E r0 r1 r2 r3 a)) (loFM_16.get (nr41 E r0 r1 r2 r3 b)) +
            (91 - 250 * b2i (E r0 w)) * qAtPN 12 loQ_17 (loFM_17.get (nr41 E r0 r1 r2 r3 a)) (loFM_17.get (nr41 E r0 r1 r2 r3 b)) :=
          fun a b w => by dsimp only [F]; unfold loBlk1427Gen loBlk1427At; dsimp only; rw [if_neg h0, if_pos h1]
        rw [hF, hF, hF]; exact sumK4Tri_toInt 12 loFM_16 loFM_17 loQ_16 loQ_17 g r0 r1 r2 r3 u0 u1 u2
      · rw [if_neg h1]
        by_cases h3 : Nat.beq (mk4 E r0 r1 r2 r3) 3 = true
        · rw [if_pos h3]
          have hF : ∀ a b w, F a b w = 250 * qAtPN 10 loQ_18 (loFM_18.get (nr41 E r0 r1 r2 r3 a)) (loFM_18.get (nr41 E r0 r1 r2 r3 b)) +
              (91 - 250 * b2i (E r0 w)) * qAtPN 10 loQ_19 (loFM_19.get (nr41 E r0 r1 r2 r3 a)) (loFM_19.get (nr41 E r0 r1 r2 r3 b)) :=
            fun a b w => by dsimp only [F]; unfold loBlk1427Gen loBlk1427At; dsimp only; rw [if_neg h0, if_neg h1, if_pos h3]
          rw [hF, hF, hF]; exact sumK4Tri_toInt 10 loFM_18 loFM_19 loQ_18 loQ_19 g r0 r1 r2 r3 u0 u1 u2
        · rw [if_neg h3]
          by_cases h7 : Nat.beq (mk4 E r0 r1 r2 r3) 7 = true
          · rw [if_pos h7]
            have hF : ∀ a b w, F a b w = 250 * qAtPN 9 loQ_20 (loFM_20.get (nr41 E r0 r1 r2 r3 a)) (loFM_20.get (nr41 E r0 r1 r2 r3 b)) +
                (91 - 250 * b2i (E r0 w)) * qAtPN 9 loQ_21 (loFM_21.get (nr41 E r0 r1 r2 r3 a)) (loFM_21.get (nr41 E r0 r1 r2 r3 b)) :=
              fun a b w => by dsimp only [F]; unfold loBlk1427Gen loBlk1427At; dsimp only; rw [if_neg h0, if_neg h1, if_neg h3, if_pos h7]
            rw [hF, hF, hF]; exact sumK4Tri_toInt 9 loFM_20 loFM_21 loQ_20 loQ_21 g r0 r1 r2 r3 u0 u1 u2
          · rw [if_neg h7]
            by_cases h12m : Nat.beq (mk4 E r0 r1 r2 r3) 12 = true
            · rw [if_pos h12m]
              have hF : ∀ a b w, F a b w = 250 * qAtPN 9 loQ_22 (loFM_22.get (nr41 E r0 r1 r2 r3 a)) (loFM_22.get (nr41 E r0 r1 r2 r3 b)) +
                  (91 - 250 * b2i (E r0 w)) * qAtPN 9 loQ_23 (loFM_23.get (nr41 E r0 r1 r2 r3 a)) (loFM_23.get (nr41 E r0 r1 r2 r3 b)) :=
                fun a b w => by dsimp only [F]; unfold loBlk1427Gen loBlk1427At; dsimp only; rw [if_neg h0, if_neg h1, if_neg h3, if_neg h7, if_pos h12m]
              rw [hF, hF, hF]; exact sumK4Tri_toInt 9 loFM_22 loFM_23 loQ_22 loQ_23 g r0 r1 r2 r3 u0 u1 u2
            · rw [if_neg h12m]
              by_cases h13m : Nat.beq (mk4 E r0 r1 r2 r3) 13 = true
              · rw [if_pos h13m]
                have hF : ∀ a b w, F a b w = 250 * qAtPN 8 loQ_24 (loFM_24.get (nr41 E r0 r1 r2 r3 a)) (loFM_24.get (nr41 E r0 r1 r2 r3 b)) +
                    (91 - 250 * b2i (E r0 w)) * qAtPN 8 loQ_25 (loFM_25.get (nr41 E r0 r1 r2 r3 a)) (loFM_25.get (nr41 E r0 r1 r2 r3 b)) :=
                  fun a b w => by dsimp only [F]; unfold loBlk1427Gen loBlk1427At; dsimp only; rw [if_neg h0, if_neg h1, if_neg h3, if_neg h7, if_neg h12m, if_pos h13m]
                rw [hF, hF, hF]; exact sumK4Tri_toInt 8 loFM_24 loFM_25 loQ_24 loQ_25 g r0 r1 r2 r3 u0 u1 u2
              · rw [if_neg h13m]
                by_cases h30 : Nat.beq (mk4 E r0 r1 r2 r3) 30 = true
                · rw [if_pos h30]
                  have hF : ∀ a b w, F a b w = 250 * qAtPN 7 loQ_26 (loFM_26.get (nr41 E r0 r1 r2 r3 a)) (loFM_26.get (nr41 E r0 r1 r2 r3 b)) +
                      (91 - 250 * b2i (E r0 w)) * qAtPN 7 loQ_27 (loFM_27.get (nr41 E r0 r1 r2 r3 a)) (loFM_27.get (nr41 E r0 r1 r2 r3 b)) :=
                    fun a b w => by dsimp only [F]; unfold loBlk1427Gen loBlk1427At; dsimp only; rw [if_neg h0, if_neg h1, if_neg h3, if_neg h7, if_neg h12m, if_neg h13m, if_pos h30]
                  rw [hF, hF, hF]; exact sumK4Tri_toInt 7 loFM_26 loFM_27 loQ_26 loQ_27 g r0 r1 r2 r3 u0 u1 u2
                · rw [if_neg h30]
                  have hF : ∀ a b w, F a b w = 0 :=
                    fun a b w => by dsimp only [F]; unfold loBlk1427Gen loBlk1427At; dsimp only; rw [if_neg h0, if_neg h1, if_neg h3, if_neg h7, if_neg h12m, if_neg h13m, if_neg h30]
                  rw [hF, hF, hF]; rfl
  · have hge : 32 ≤ mk4 E r0 r1 r2 r3 := by
      unfold mk4 E; rw [he23]; simp only [bN, ↓reduceIte]; exact mk4_ge32
    simp only [↓reduceIte, PN.toInt_zero, F, loBlk1427Gen, loBlk1427At_ge32 E r0 r1 r2 r3 _ _ _ hge]; rfl

/-! #### 7.6 `k = 5` Policies (`loK5PolPN`) & Blocks (`loBlk2841PN`, `spl2_sym` × 2 + `e24 || e34` pruning!) -/

def loK5PolLeaf (g : G7) (r0 r1 r2 r3 r4 : V7) : List V7 → PN
  | [x, y] =>
    if g.ed r2 r4 || g.ed r3 r4 then PN.zero
    else
      let m5 := bN (g.ed r0 r1) + 2 * bN (g.ed r0 r2) + 4 * bN (g.ed r0 r3) + 8 * bN (g.ed r0 r4) +
                16 * bN (g.ed r1 r2) + 32 * bN (g.ed r1 r3) + 64 * bN (g.ed r1 r4) + 128 * bN (g.ed r2 r3)
      let n0x := !(g.ed r0 x); let n0y := !(g.ed r0 y)
      let n1x := !(g.ed r1 x); let n1y := !(g.ed r1 y)
      let n2x := !(g.ed r2 x); let n2y := !(g.ed r2 y)
      let n3x := !(g.ed r3 x); let n3y := !(g.ed r3 y)
      let n4x := !(g.ed r4 x); let n4y := !(g.ed r4 y)
      let xy := g.ed x y
      if Nat.beq m5 0 then
        ((exact4s2LoPN n0x n0y xy).scaleNat 1228973).add
        ((padLoPN 2285 (n0x && n1x) (n0y && n1y) xy).scaleNat 38)
      else if Nat.beq m5 20 then
        let px0312 := !((g.ed r0 x || g.ed r3 x) && (g.ed r1 x || g.ed r2 x))
        let py0312 := !((g.ed r0 y || g.ed r3 y) && (g.ed r1 y || g.ed r2 y))
        ((padLoPN 643 px0312 py0312 xy).scaleNat 162862).add
        (((padLoPN 286 (n0x && n1x) (n0y && n1y) xy).scaleNat 47846500).add
         ((padLoPN 825 px0312 py0312 xy).scaleNat 33514257))
      else if Nat.beq m5 21 then
        ((padLoPN 267 (n0x && n4x) (n0y && n4y) xy).scaleNat 155329080).add
        ((padLoPN 337 (n2x && n4x) (n2y && n4y) xy).scaleNat 1793190)
      else if Nat.beq m5 28 then
        let px0312 := !((g.ed r0 x || g.ed r3 x) && (g.ed r1 x || g.ed r2 x))
        let py0312 := !((g.ed r0 y || g.ed r3 y) && (g.ed r1 y || g.ed r2 y))
        ((padLoPN 186 (n0x && n1x) (n0y && n1y) xy).scaleNat 48479733).add
        (((padLoPN 800 px0312 py0312 xy).scaleNat 24521653).add
         ((padLoPN 272 (n1x && n3x) (n1y && n3y) xy).scaleNat 99503548))
      else if Nat.beq m5 29 then
        (padLoPN 324 (n1x && n3x) (n1y && n3y) xy).scaleNat 477353027
      else if Nat.beq m5 58 then
        let px0413 := !((g.ed r0 x || g.ed r4 x) && (g.ed r1 x || g.ed r3 x))
        let py0413 := !((g.ed r0 y || g.ed r4 y) && (g.ed r1 y || g.ed r3 y))
        ((((padLoPN 482 (n2x && n3x) (n2y && n3y) xy).scaleNat 293221).add
          ((padLoPN 329 px0413 py0413 xy).scaleNat 27118)).add
         (((padLoPN 653 px0413 py0413 xy).scaleNat 446232).add
          ((padLoPN 244 (n0x && n1x) (n0y && n1y) xy).scaleNat 3204015))).add
        ((((padLoPN 235 (n0x && n3x) (n0y && n3y) xy).scaleNat 158044581).add
          ((padLoPN 280 (n3x && n4x) (n3y && n4y) xy).scaleNat 53518553)).add
         ((((padLoPN 360 (n2x && n3x) (n2y && n3y) xy).scaleNat 122124790).add
           ((padLoPN 771 px0413 py0413 xy).scaleNat 101834573)).add
          ((padLoPN 285 (n0x && n1x) (n0y && n1y) xy).scaleNat 43591455)))
      else if Nat.beq m5 62 then
        (padLoPN 346 (n0x && n1x) (n0y && n1y) xy).scaleNat 1261323
      else if Nat.beq m5 220 then
        (padLoPN 263 (n0x && n1x) (n0y && n1y) xy).scaleNat 38218863
      else PN.zero
  | _ => PN.zero

def loK5PolPN (g : G7) : PN :=
  (peel1PN v7All fun r0 rem1 =>
    peel1PN rem1 fun r1 rem2 =>
      peel1PN rem2 fun r2 rem3 =>
        peel1PN rem3 fun r3 rem4 =>
          peel1PN rem4 (loK5PolLeaf g r0 r1 r2 r3)).scaleNat 2

private theorem loK5PolAt_ge256 {α : Type} (E : α → α → Bool) (r0 r1 r2 r3 r4 x y : α) {m5 : Nat}
    (h : 256 ≤ m5) : loK5PolAt E r0 r1 r2 r3 r4 x y m5 = 0 := by
  unfold loK5PolAt
  rw [beq_false_of_lt (by omega : 0 < m5), beq_false_of_lt (by omega : 20 < m5),
      beq_false_of_lt (by omega : 21 < m5), beq_false_of_lt (by omega : 28 < m5),
      beq_false_of_lt (by omega : 29 < m5), beq_false_of_lt (by omega : 58 < m5),
      beq_false_of_lt (by omega : 62 < m5), beq_false_of_lt (by omega : 220 < m5)]
  rfl

private theorem loK5PolAt_sym {α : Type} {E : α → α → Bool} (hE : ∀ u v, E u v = E v u)
    (r0 r1 r2 r3 r4 x y : α) (m5 : Nat) :
    loK5PolAt E r0 r1 r2 r3 r4 x y m5 = loK5PolAt E r0 r1 r2 r3 r4 y x m5 := by
  unfold loK5PolAt
  dsimp only
  rw [hE y x]
  apply ite_congr_eq; · exact add_eq_of_eq (mul_eq_of_eq _ (exact4s2LoInt_sym _ _ _)) (mul_eq_of_eq _ (padLoInt_sym _ _ _ _))
  apply ite_congr_eq; · exact add_eq_of_eq (mul_eq_of_eq _ (padLoInt_sym _ _ _ _)) (add_eq_of_eq (mul_eq_of_eq _ (padLoInt_sym _ _ _ _)) (mul_eq_of_eq _ (padLoInt_sym _ _ _ _)))
  apply ite_congr_eq; · exact add_eq_of_eq (mul_eq_of_eq _ (padLoInt_sym _ _ _ _)) (mul_eq_of_eq _ (padLoInt_sym _ _ _ _))
  apply ite_congr_eq; · exact add_eq_of_eq (mul_eq_of_eq _ (padLoInt_sym _ _ _ _)) (add_eq_of_eq (mul_eq_of_eq _ (padLoInt_sym _ _ _ _)) (mul_eq_of_eq _ (padLoInt_sym _ _ _ _)))
  apply ite_congr_eq; · exact mul_eq_of_eq _ (padLoInt_sym _ _ _ _)
  apply ite_congr_eq
  · exact add_eq_of_eq
      (add_eq_of_eq
        (add_eq_of_eq (mul_eq_of_eq _ (padLoInt_sym _ _ _ _)) (mul_eq_of_eq _ (padLoInt_sym _ _ _ _)))
        (add_eq_of_eq (mul_eq_of_eq _ (padLoInt_sym _ _ _ _)) (mul_eq_of_eq _ (padLoInt_sym _ _ _ _))))
      (add_eq_of_eq
        (add_eq_of_eq (mul_eq_of_eq _ (padLoInt_sym _ _ _ _)) (mul_eq_of_eq _ (padLoInt_sym _ _ _ _)))
        (add_eq_of_eq
          (add_eq_of_eq (mul_eq_of_eq _ (padLoInt_sym _ _ _ _)) (mul_eq_of_eq _ (padLoInt_sym _ _ _ _)))
          (mul_eq_of_eq _ (padLoInt_sym _ _ _ _))))
  apply ite_congr_eq; · exact mul_eq_of_eq _ (padLoInt_sym _ _ _ _)
  apply ite_congr_eq; · exact mul_eq_of_eq _ (padLoInt_sym _ _ _ _)
  rfl

theorem loK5PolPN_toInt (g : G7) :
    (loK5PolPN g).toInt =
      sumAllPerm 7 (fun p =>
        loK5PolGen (fun i j => g.ed (fin7ToV7 i) (fin7ToV7 j)) (p 0) (p 1) (p 2) (p 3) (p 4) (p 5) (p 6)) := by
  let E : Fin 7 → Fin 7 → Bool := fun i j => g.ed (fin7ToV7 i) (fin7ToV7 j)
  have hEsym : ∀ u v, E u v = E v u := g7_ed_fin_sym g
  rw [sumAllPerm_eq_sumPermList 7]
  unfold loK5PolPN
  rw [PN.toInt_scaleNat, v7All_eq]
  change (2 : Int) * _ = _
  apply peel1PN_toInt_scale 2 (finList 7); intro r0 hr0
  have h6len : ((finList 7).erase r0).length = 6 := by have := length_erase_mem hr0; change _ + 1 = 7 at this; omega
  have h6nd : ((finList 7).erase r0).Nodup := nodup_erase (nodup_finList 7) r0
  apply peel1PN_toInt_scale 2 ((finList 7).erase r0); intro r1 hr1
  have h5len : (((finList 7).erase r0).erase r1).length = 5 := by have := length_erase_mem hr1; omega
  have h5nd : (((finList 7).erase r0).erase r1).Nodup := nodup_erase h6nd r1
  apply peel1PN_toInt_scale 2 (((finList 7).erase r0).erase r1); intro r2 hr2
  have h4len : ((((finList 7).erase r0).erase r1).erase r2).length = 4 := by have := length_erase_mem hr2; omega
  have h4nd : ((((finList 7).erase r0).erase r1).erase r2).Nodup := nodup_erase h5nd r2
  apply peel1PN_toInt_scale 2 ((((finList 7).erase r0).erase r1).erase r2); intro r3 hr3
  have h3len : (((((finList 7).erase r0).erase r1).erase r2).erase r3).length = 3 := by have := length_erase_mem hr3; omega
  have h3nd : (((((finList 7).erase r0).erase r1).erase r2).erase r3).Nodup := nodup_erase h4nd r3
  apply peel1PN_toInt_scale 2 (((((finList 7).erase r0).erase r1).erase r2).erase r3); intro r4 hr4
  have h2len : ((((((finList 7).erase r0).erase r1).erase r2).erase r3).erase r4).length = 2 := by have := length_erase_mem hr4; omega
  have h2nd : ((((((finList 7).erase r0).erase r1).erase r2).erase r3).erase r4).Nodup := nodup_erase h3nd r4
  obtain ⟨x, y, hEq⟩ := list_eq_2 h2len
  rw [hEq] at h2nd ⊢
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at h2nd
  have hxy : x ≠ y := h2nd.1
  let F : Fin 7 → Fin 7 → Int := fun a b => loK5PolGen E r0 r1 r2 r3 r4 a b
  have hsym : ∀ a b, F a b = F b a := fun a b => loK5PolAt_sym hEsym r0 r1 r2 r3 r4 a b _
  have hspl := spl2_sym x y hxy F hsym
  apply eq_spl_of_fun hspl (fun _ => rfl)
  congr 1
  dsimp only [List.map, loK5PolLeaf]
  cases he24 : g.ed (fin7ToV7 r2) (fin7ToV7 r4) <;> cases he34 : g.ed (fin7ToV7 r3) (fin7ToV7 r4)
  · have hm5eq : bN (g.ed (fin7ToV7 r0) (fin7ToV7 r1)) + 2 * bN (g.ed (fin7ToV7 r0) (fin7ToV7 r2)) +
        4 * bN (g.ed (fin7ToV7 r0) (fin7ToV7 r3)) + 8 * bN (g.ed (fin7ToV7 r0) (fin7ToV7 r4)) +
        16 * bN (g.ed (fin7ToV7 r1) (fin7ToV7 r2)) + 32 * bN (g.ed (fin7ToV7 r1) (fin7ToV7 r3)) +
        64 * bN (g.ed (fin7ToV7 r1) (fin7ToV7 r4)) + 128 * bN (g.ed (fin7ToV7 r2) (fin7ToV7 r3)) =
        mk5 E r0 r1 r2 r3 r4 := by
      unfold mk5 E; rw [he24, he34]; simp [bN]
    simp only [Bool.false_or, Bool.false_eq_true, ↓reduceIte, hm5eq]
    dsimp only [F]; unfold loK5PolGen loK5PolAt; dsimp only
    apply ite_pn_toInt; · simp only [PN.toInt_add, PN.toInt_scaleNat, exact4s2LoPN_toInt, padLoPN_toInt]; rfl
    apply ite_pn_toInt; · simp only [PN.toInt_add, PN.toInt_scaleNat, padLoPN_toInt]; rfl
    apply ite_pn_toInt; · simp only [PN.toInt_add, PN.toInt_scaleNat, padLoPN_toInt]; rfl
    apply ite_pn_toInt; · simp only [PN.toInt_add, PN.toInt_scaleNat, padLoPN_toInt]; rfl
    apply ite_pn_toInt; · simp only [PN.toInt_scaleNat, padLoPN_toInt]; rfl
    apply ite_pn_toInt; · simp only [PN.toInt_add, PN.toInt_scaleNat, padLoPN_toInt]; rfl
    apply ite_pn_toInt; · simp only [PN.toInt_scaleNat, padLoPN_toInt]; rfl
    apply ite_pn_toInt; · simp only [PN.toInt_scaleNat, padLoPN_toInt]; rfl
    exact PN.toInt_zero
  · have hge : 256 ≤ mk5 E r0 r1 r2 r3 r4 := by
      unfold mk5 E; rw [he24, he34]; simp only [bN, ↓reduceIte]; exact mk5_ge256_b
    simp only [Bool.or_true, ↓reduceIte, PN.toInt_zero, F, loK5PolGen, loK5PolAt_ge256 E r0 r1 r2 r3 r4 _ _ hge]
  · have hge : 256 ≤ mk5 E r0 r1 r2 r3 r4 := by
      unfold mk5 E; rw [he24, he34]; simp only [bN, ↓reduceIte]; exact mk5_ge256_a
    simp only [Bool.true_or, ↓reduceIte, PN.toInt_zero, F, loK5PolGen, loK5PolAt_ge256 E r0 r1 r2 r3 r4 _ _ hge]
  · have hge : 256 ≤ mk5 E r0 r1 r2 r3 r4 := by
      unfold mk5 E; rw [he24, he34]; simp only [bN, ↓reduceIte]; exact mk5_ge256_a
    simp only [Bool.true_or, ↓reduceIte, PN.toInt_zero, F, loK5PolGen, loK5PolAt_ge256 E r0 r1 r2 r3 r4 _ _ hge]

def loBlk2841Leaf (g : G7) (r0 r1 r2 r3 r4 : V7) : List V7 → PN
  | [x, y] =>
    if g.ed r2 r4 || g.ed r3 r4 then PN.zero
    else
      let m5 := bN (g.ed r0 r1) + 2 * bN (g.ed r0 r2) + 4 * bN (g.ed r0 r3) + 8 * bN (g.ed r0 r4) +
                16 * bN (g.ed r1 r2) + 32 * bN (g.ed r1 r3) + 64 * bN (g.ed r1 r4) + 128 * bN (g.ed r2 r3)
      let na := nr51 g.ed r0 r1 r2 r3 r4 x
      let nb := nr51 g.ed r0 r1 r2 r3 r4 y
      if Nat.beq m5 0 then evalBlkPN1 32 loFM_28 loQ_28 na nb
      else if Nat.beq m5 1 then evalBlkPN1 24 loFM_29 loQ_29 na nb
      else if Nat.beq m5 3 then evalBlkPN1 20 loFM_30 loQ_30 na nb
      else if Nat.beq m5 7 then evalBlkPN1 18 loFM_31 loQ_31 na nb
      else if Nat.beq m5 15 then evalBlkPN1 17 loFM_32 loQ_32 na nb
      else if Nat.beq m5 20 then evalBlkPN1 18 loFM_33 loQ_33 na nb
      else if Nat.beq m5 21 then evalBlkPN1 16 loFM_34 loQ_34 na nb
      else if Nat.beq m5 28 then evalBlkPN1 15 loFM_35 loQ_35 na nb
      else if Nat.beq m5 29 then evalBlkPN1 14 loFM_36 loQ_36 na nb
      else if Nat.beq m5 54 then evalBlkPN1 14 loFM_37 loQ_37 na nb
      else if Nat.beq m5 58 then evalBlkPN1 13 loFM_38 loQ_38 na nb
      else if Nat.beq m5 62 then evalBlkPN1 12 loFM_39 loQ_39 na nb
      else if Nat.beq m5 126 then evalBlkPN1 11 loFM_40 loQ_40 na nb
      else if Nat.beq m5 220 then evalBlkPN1 11 loFM_41 loQ_41 na nb
      else PN.zero
  | _ => PN.zero

def loBlk2841PN (g : G7) : PN :=
  (peel1PN v7All fun r0 rem1 =>
    peel1PN rem1 fun r1 rem2 =>
      peel1PN rem2 fun r2 rem3 =>
        peel1PN rem3 fun r3 rem4 =>
          peel1PN rem4 (loBlk2841Leaf g r0 r1 r2 r3)).scaleNat 500

private theorem loBlk2841At_ge256 {α : Type} (E : α → α → Bool) (r0 r1 r2 r3 r4 x y : α) {m5 : Nat}
    (h : 256 ≤ m5) : loBlk2841At E r0 r1 r2 r3 r4 x y m5 = 0 := by
  unfold loBlk2841At
  rw [beq_false_of_lt (by omega : 0 < m5), beq_false_of_lt (by omega : 1 < m5),
      beq_false_of_lt (by omega : 3 < m5), beq_false_of_lt (by omega : 7 < m5),
      beq_false_of_lt (by omega : 15 < m5), beq_false_of_lt (by omega : 20 < m5),
      beq_false_of_lt (by omega : 21 < m5), beq_false_of_lt (by omega : 28 < m5),
      beq_false_of_lt (by omega : 29 < m5), beq_false_of_lt (by omega : 54 < m5),
      beq_false_of_lt (by omega : 58 < m5), beq_false_of_lt (by omega : 62 < m5),
      beq_false_of_lt (by omega : 126 < m5), beq_false_of_lt (by omega : 220 < m5)]
  rfl

private theorem loBlk2841At_sym {α : Type} (E : α → α → Bool) (r0 r1 r2 r3 r4 x y : α) (m5 : Nat) :
    loBlk2841At E r0 r1 r2 r3 r4 x y m5 = loBlk2841At E r0 r1 r2 r3 r4 y x m5 := by
  unfold loBlk2841At; dsimp only
  apply ite_congr_eq; · exact qAtPN_sym_nf loQ_ok_28 32 rfl _ _
  apply ite_congr_eq; · exact qAtPN_sym_nf loQ_ok_29 24 rfl _ _
  apply ite_congr_eq; · exact qAtPN_sym_nf loQ_ok_30 20 rfl _ _
  apply ite_congr_eq; · exact qAtPN_sym_nf loQ_ok_31 18 rfl _ _
  apply ite_congr_eq; · exact qAtPN_sym_nf loQ_ok_32 17 rfl _ _
  apply ite_congr_eq; · exact qAtPN_sym_nf loQ_ok_33 18 rfl _ _
  apply ite_congr_eq; · exact qAtPN_sym_nf loQ_ok_34 16 rfl _ _
  apply ite_congr_eq; · exact qAtPN_sym_nf loQ_ok_35 15 rfl _ _
  apply ite_congr_eq; · exact qAtPN_sym_nf loQ_ok_36 14 rfl _ _
  apply ite_congr_eq; · exact qAtPN_sym_nf loQ_ok_37 14 rfl _ _
  apply ite_congr_eq; · exact qAtPN_sym_nf loQ_ok_38 13 rfl _ _
  apply ite_congr_eq; · exact qAtPN_sym_nf loQ_ok_39 12 rfl _ _
  apply ite_congr_eq; · exact qAtPN_sym_nf loQ_ok_40 11 rfl _ _
  apply ite_congr_eq; · exact qAtPN_sym_nf loQ_ok_41 11 rfl _ _
  rfl

theorem loBlk2841PN_toInt (g : G7) :
    (loBlk2841PN g).toInt =
      sumAllPerm 7 (fun p =>
        loBlk2841Gen (fun i j => g.ed (fin7ToV7 i) (fin7ToV7 j)) (p 0) (p 1) (p 2) (p 3) (p 4) (p 5) (p 6)) := by
  let E : Fin 7 → Fin 7 → Bool := fun i j => g.ed (fin7ToV7 i) (fin7ToV7 j)
  unfold loBlk2841Gen
  rw [sumAllPerm_mul_left, sumAllPerm_eq_sumPermList 7]
  unfold loBlk2841PN
  rw [PN.toInt_scaleNat, v7All_eq]
  have hc : ((500 : Nat) : Int) = (250 : Int) * 2 := rfl
  rw [hc, mul_assoc_int]
  congr 1
  apply peel1PN_toInt_scale 2 (finList 7); intro r0 hr0
  have h6len : ((finList 7).erase r0).length = 6 := by have := length_erase_mem hr0; change _ + 1 = 7 at this; omega
  have h6nd : ((finList 7).erase r0).Nodup := nodup_erase (nodup_finList 7) r0
  apply peel1PN_toInt_scale 2 ((finList 7).erase r0); intro r1 hr1
  have h5len : (((finList 7).erase r0).erase r1).length = 5 := by have := length_erase_mem hr1; omega
  have h5nd : (((finList 7).erase r0).erase r1).Nodup := nodup_erase h6nd r1
  apply peel1PN_toInt_scale 2 (((finList 7).erase r0).erase r1); intro r2 hr2
  have h4len : ((((finList 7).erase r0).erase r1).erase r2).length = 4 := by have := length_erase_mem hr2; omega
  have h4nd : ((((finList 7).erase r0).erase r1).erase r2).Nodup := nodup_erase h5nd r2
  apply peel1PN_toInt_scale 2 ((((finList 7).erase r0).erase r1).erase r2); intro r3 hr3
  have h3len : (((((finList 7).erase r0).erase r1).erase r2).erase r3).length = 3 := by have := length_erase_mem hr3; omega
  have h3nd : (((((finList 7).erase r0).erase r1).erase r2).erase r3).Nodup := nodup_erase h4nd r3
  apply peel1PN_toInt_scale 2 (((((finList 7).erase r0).erase r1).erase r2).erase r3); intro r4 hr4
  have h2len : ((((((finList 7).erase r0).erase r1).erase r2).erase r3).erase r4).length = 2 := by have := length_erase_mem hr4; omega
  have h2nd : ((((((finList 7).erase r0).erase r1).erase r2).erase r3).erase r4).Nodup := nodup_erase h3nd r4
  obtain ⟨x, y, hEq⟩ := list_eq_2 h2len
  rw [hEq] at h2nd ⊢
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at h2nd
  have hxy : x ≠ y := h2nd.1
  let F : Fin 7 → Fin 7 → Int := fun a b => loBlk2841At E r0 r1 r2 r3 r4 a b (mk5 E r0 r1 r2 r3 r4)
  have hsym : ∀ a b, F a b = F b a := fun a b => loBlk2841At_sym E r0 r1 r2 r3 r4 a b _
  have hspl := spl2_sym x y hxy F hsym
  apply eq_spl_of_fun hspl (fun _ => rfl)
  congr 1
  dsimp only [List.map, loBlk2841Leaf]
  cases he24 : g.ed (fin7ToV7 r2) (fin7ToV7 r4) <;> cases he34 : g.ed (fin7ToV7 r3) (fin7ToV7 r4)
  · have hm5eq : bN (g.ed (fin7ToV7 r0) (fin7ToV7 r1)) + 2 * bN (g.ed (fin7ToV7 r0) (fin7ToV7 r2)) +
        4 * bN (g.ed (fin7ToV7 r0) (fin7ToV7 r3)) + 8 * bN (g.ed (fin7ToV7 r0) (fin7ToV7 r4)) +
        16 * bN (g.ed (fin7ToV7 r1) (fin7ToV7 r2)) + 32 * bN (g.ed (fin7ToV7 r1) (fin7ToV7 r3)) +
        64 * bN (g.ed (fin7ToV7 r1) (fin7ToV7 r4)) + 128 * bN (g.ed (fin7ToV7 r2) (fin7ToV7 r3)) =
        mk5 E r0 r1 r2 r3 r4 := by
      unfold mk5 E; rw [he24, he34]; simp [bN]
    simp only [Bool.false_or, Bool.false_eq_true, ↓reduceIte, hm5eq]
    dsimp only [F]; unfold loBlk2841At; dsimp only
    apply ite_pn_toInt; · exact evalBlkPN1_toInt 32 loFM_28 loQ_28 _ _
    apply ite_pn_toInt; · exact evalBlkPN1_toInt 24 loFM_29 loQ_29 _ _
    apply ite_pn_toInt; · exact evalBlkPN1_toInt 20 loFM_30 loQ_30 _ _
    apply ite_pn_toInt; · exact evalBlkPN1_toInt 18 loFM_31 loQ_31 _ _
    apply ite_pn_toInt; · exact evalBlkPN1_toInt 17 loFM_32 loQ_32 _ _
    apply ite_pn_toInt; · exact evalBlkPN1_toInt 18 loFM_33 loQ_33 _ _
    apply ite_pn_toInt; · exact evalBlkPN1_toInt 16 loFM_34 loQ_34 _ _
    apply ite_pn_toInt; · exact evalBlkPN1_toInt 15 loFM_35 loQ_35 _ _
    apply ite_pn_toInt; · exact evalBlkPN1_toInt 14 loFM_36 loQ_36 _ _
    apply ite_pn_toInt; · exact evalBlkPN1_toInt 14 loFM_37 loQ_37 _ _
    apply ite_pn_toInt; · exact evalBlkPN1_toInt 13 loFM_38 loQ_38 _ _
    apply ite_pn_toInt; · exact evalBlkPN1_toInt 12 loFM_39 loQ_39 _ _
    apply ite_pn_toInt; · exact evalBlkPN1_toInt 11 loFM_40 loQ_40 _ _
    apply ite_pn_toInt; · exact evalBlkPN1_toInt 11 loFM_41 loQ_41 _ _
    exact PN.toInt_zero
  · have hge : 256 ≤ mk5 E r0 r1 r2 r3 r4 := by
      unfold mk5 E; rw [he24, he34]; simp only [bN, ↓reduceIte]; exact mk5_ge256_b
    simp only [Bool.or_true, ↓reduceIte, PN.toInt_zero, F, loBlk2841At_ge256 E r0 r1 r2 r3 r4 _ _ hge]
  · have hge : 256 ≤ mk5 E r0 r1 r2 r3 r4 := by
      unfold mk5 E; rw [he24, he34]; simp only [bN, ↓reduceIte]; exact mk5_ge256_a
    simp only [Bool.true_or, ↓reduceIte, PN.toInt_zero, F, loBlk2841At_ge256 E r0 r1 r2 r3 r4 _ _ hge]
  · have hge : 256 ≤ mk5 E r0 r1 r2 r3 r4 := by
      unfold mk5 E; rw [he24, he34]; simp only [bN, ↓reduceIte]; exact mk5_ge256_a
    simp only [Bool.true_or, ↓reduceIte, PN.toInt_zero, F, loBlk2841At_ge256 E r0 r1 r2 r3 r4 _ _ hge]

/-! ### 8. Combined `loModelNeg` & `loModelNeg_sound` -/

def loModelPN (g : G7) : PN :=
  let pol := (loUnifPN g).add ((loK3PolPN g).add (loK5PolPN g))
  let blk := (loK01PN g).add ((loK2PN g).add (((loBlk7PN g).add (loBlk813PN g)).add
              ((loBlk1427PN g).add (loBlk2841PN g))))
  pol.add (blk.scaleNat 200000)

theorem loModelPN_toInt (g : G7) :
    (loModelPN g).toInt =
      sumAllPerm 7 (fun p =>
        loTotalGen (fun i j => g.ed (fin7ToV7 i) (fin7ToV7 j))
          (p 0) (p 1) (p 2) (p 3) (p 4) (p 5) (p 6)) := by
  let E : Fin 7 → Fin 7 → Bool := fun i j => g.ed (fin7ToV7 i) (fin7ToV7 j)
  have hpol : ((loUnifPN g).add ((loK3PolPN g).add (loK5PolPN g))).toInt =
      sumAllPerm 7 (fun p => loPolSumGen E (p 0) (p 1) (p 2) (p 3) (p 4) (p 5) (p 6)) := by
    rw [PN.toInt_add, PN.toInt_add, loUnifPN_toInt, loK3PolPN_toInt, loK5PolPN_toInt,
        ← sumAllPerm_add, ← sumAllPerm_add]
    rfl
  have hblk : ((loK01PN g).add ((loK2PN g).add (((loBlk7PN g).add (loBlk813PN g)).add
      ((loBlk1427PN g).add (loBlk2841PN g))))).toInt =
      sumAllPerm 7 (fun p => loBlkSumGen E (p 0) (p 1) (p 2) (p 3) (p 4) (p 5) (p 6)) := by
    rw [PN.toInt_add, PN.toInt_add, PN.toInt_add, PN.toInt_add, PN.toInt_add,
        loK01PN_toInt, loK2PN_toInt, loBlk7PN_toInt, loBlk813PN_toInt, loBlk1427PN_toInt, loBlk2841PN_toInt,
        ← sumAllPerm_add, ← sumAllPerm_add, ← sumAllPerm_add, ← sumAllPerm_add, ← sumAllPerm_add]
    rfl
  unfold loModelPN
  rw [PN.toInt_add, PN.toInt_scaleNat, hpol, hblk]
  change _ + (200000 : Int) * _ = _
  rw [← sumAllPerm_mul_left, ← sumAllPerm_add]
  rfl

/-- Pure-kernel predicate checking strict negativity of canonical LO model `em`. -/
def loModelNeg (em : Nat) : Bool :=
  (loModelPN (g7OfMask em)).isNeg

theorem loModelNeg_sound (em : Nat) (h : loModelNeg em = true) :
    sumAllPerm 7 (fun p =>
      loTotalGen (fun i j : Fin 7 => hedge 7 em i.val j.val)
        (p 0) (p 1) (p 2) (p 3) (p 4) (p 5) (p 6)) < 0 := by
  have hlt : (loModelPN (g7OfMask em)).toInt < 0 := PN.isNeg_sound h
  rw [loModelPN_toInt] at hlt
  have hed : (fun i j : Fin 7 => (g7OfMask em).ed (fin7ToV7 i) (fin7ToV7 j)) =
      (fun i j : Fin 7 => hedge 7 em i.val j.val) := by
    funext i j
    rw [g7OfMask_ed em (fin7ToV7 i) (fin7ToV7 j), v7ToFin7_fin7ToV7, v7ToFin7_fin7ToV7]
  rwa [hed] at hlt

end NutzV9.LoEval
