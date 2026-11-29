/-
  Erdős #128 Pure Lean 4 Certificate: Pure-GMP `PN` HI Model Evaluator & Symbolic Bridge.
  Bridges the ultra-fast `PN` (`Nat × Nat`) kernel evaluator (`hiModelNeg`) to the exact `Int`
  formulation (`sumAllPerm 5 (hiTotalInt ...)`) with 100% kernel rigor (ZERO `sorry`, ZERO `native_decide`).
-/

import NutzV9_Types
import NutzV9_FiniteReduction
import NutzV9_Symmetry
import NutzV9_CanonFast
import NutzV9_PSD
import NutzV9_HiCertData
import NutzV9_HiGram

namespace NutzV9.HiEval

open NutzV9 NutzV9.Finite NutzV9.Symmetry NutzV9.Fast NutzV9.PSD NutzV9.HiCertData NutzV9.HiGram

/-! ### 1. 6-Vertex Inductive Graph (`V6`, `G6`) & Equivalence to `hedge 6 em` -/

inductive V6 where | v0 | v1 | v2 | v3 | v4 | v5
deriving DecidableEq

structure G6 where
  e01 : Bool
  e02 : Bool
  e03 : Bool
  e04 : Bool
  e05 : Bool
  e12 : Bool
  e13 : Bool
  e14 : Bool
  e15 : Bool
  e23 : Bool
  e24 : Bool
  e25 : Bool
  e34 : Bool
  e35 : Bool
  e45 : Bool

@[inline] def G6.ed (g : G6) : V6 → V6 → Bool
  | .v0, .v1 | .v1, .v0 => g.e01
  | .v0, .v2 | .v2, .v0 => g.e02
  | .v0, .v3 | .v3, .v0 => g.e03
  | .v0, .v4 | .v4, .v0 => g.e04
  | .v0, .v5 | .v5, .v0 => g.e05
  | .v1, .v2 | .v2, .v1 => g.e12
  | .v1, .v3 | .v3, .v1 => g.e13
  | .v1, .v4 | .v4, .v1 => g.e14
  | .v1, .v5 | .v5, .v1 => g.e15
  | .v2, .v3 | .v3, .v2 => g.e23
  | .v2, .v4 | .v4, .v2 => g.e24
  | .v2, .v5 | .v5, .v2 => g.e25
  | .v3, .v4 | .v4, .v3 => g.e34
  | .v3, .v5 | .v5, .v3 => g.e35
  | .v4, .v5 | .v5, .v4 => g.e45
  | _, _ => false

def v6ToFin6 : V6 → Fin 6
  | .v0 => ⟨0, by omega⟩ | .v1 => ⟨1, by omega⟩ | .v2 => ⟨2, by omega⟩
  | .v3 => ⟨3, by omega⟩ | .v4 => ⟨4, by omega⟩ | .v5 => ⟨5, by omega⟩

def fin6ToV6 (i : Fin 6) : V6 :=
  match i.val with
  | 0 => .v0 | 1 => .v1 | 2 => .v2 | 3 => .v3 | 4 => .v4 | _ => .v5

theorem fin6ToV6_v6ToFin6 (v : V6) : fin6ToV6 (v6ToFin6 v) = v := by
  cases v <;> rfl

theorem v6ToFin6_fin6ToV6 (i : Fin 6) : v6ToFin6 (fin6ToV6 i) = i := by
  rcases i with ⟨v, hv⟩
  match v with
  | 0 | 1 | 2 | 3 | 4 | 5 => rfl
  | k + 6 => omega

def g6OfMask (em : Nat) : G6 :=
  { e01 := Nat.beq (Nat.mod em 2) 1
    e02 := Nat.beq (Nat.mod (Nat.div em 2) 2) 1
    e03 := Nat.beq (Nat.mod (Nat.div em 4) 2) 1
    e04 := Nat.beq (Nat.mod (Nat.div em 8) 2) 1
    e05 := Nat.beq (Nat.mod (Nat.div em 16) 2) 1
    e12 := Nat.beq (Nat.mod (Nat.div em 32) 2) 1
    e13 := Nat.beq (Nat.mod (Nat.div em 64) 2) 1
    e14 := Nat.beq (Nat.mod (Nat.div em 128) 2) 1
    e15 := Nat.beq (Nat.mod (Nat.div em 256) 2) 1
    e23 := Nat.beq (Nat.mod (Nat.div em 512) 2) 1
    e24 := Nat.beq (Nat.mod (Nat.div em 1024) 2) 1
    e25 := Nat.beq (Nat.mod (Nat.div em 2048) 2) 1
    e34 := Nat.beq (Nat.mod (Nat.div em 4096) 2) 1
    e35 := Nat.beq (Nat.mod (Nat.div em 8192) 2) 1
    e45 := Nat.beq (Nat.mod (Nat.div em 16384) 2) 1 }

private theorem bitEqAux (em b : Nat) :
    Nat.beq (Nat.mod (Nat.div em (2 ^ b)) 2) 1 = (((em >>> b) &&& 1) == 1) := by
  have h := bitP_eq_testBit em b
  rw [← NutzV9.Canon.testBit_eq_bit] at h
  exact h

private theorem bitEq0 (em : Nat) :
    Nat.beq (Nat.mod em 2) 1 = (((em >>> 0) &&& 1) == 1) := by
  have h := bitEqAux em 0
  have hdiv : Nat.div em (2 ^ 0) = em := Nat.div_one em
  rwa [hdiv] at h

theorem g6OfMask_ed (em : Nat) (u v : V6) :
    (g6OfMask em).ed u v = hedge 6 em (v6ToFin6 u).val (v6ToFin6 v).val := by
  cases u <;> cases v <;>
    simp only [G6.ed, g6OfMask, v6ToFin6, hedge, eidx]
  all_goals first
    | rfl
    | exact bitEq0 em
    | exact bitEqAux em 1
    | exact bitEqAux em 2
    | exact bitEqAux em 3
    | exact bitEqAux em 4
    | exact bitEqAux em 5
    | exact bitEqAux em 6
    | exact bitEqAux em 7
    | exact bitEqAux em 8
    | exact bitEqAux em 9
    | exact bitEqAux em 10
    | exact bitEqAux em 11
    | exact bitEqAux em 12
    | exact bitEqAux em 13
    | exact bitEqAux em 14

theorem g6OfMask_ed_fin (em : Nat) (i j : Fin 6) :
    (g6OfMask em).ed (fin6ToV6 i) (fin6ToV6 j) = hedge 6 em i.val j.val := by
  rw [g6OfMask_ed, v6ToFin6_fin6ToV6, v6ToFin6_fin6ToV6]

/-! ### 2. Exact `Int` vs Pure-`PN` Policy & PSD Block Primitives -/

@[inline] def bN (b : Bool) : Nat := if b then 1 else 0

/-- Exact `Int` formula for TAU policy row (`i ∈ {2, 3, 4, 5, 9, 10, 11}`). -/
def tauHiInt (f1 f2 c1 c2 fx fy lx ly xy : Bool) : Int :=
  let c2v : Int := b2i c1 * b2i c2
  let t1 : Int := 1 - 2 * b2i f1
  let t2 : Int := 1 - 2 * b2i f2
  let ctv : Int := b2i c1 * t2 + b2i c2 * t1
  let t2v : Int := t1 * t2
  let num : Int :=
    if xy then 300 * (4 * b2i fx * b2i fy * c2v + (b2i fx * b2i ly + b2i lx * b2i fy) * ctv + b2i lx * b2i ly * t2v)
    else 0
  125 * num - 7896 * c2v

/-- Pure-`PN` zero-`Int` evaluator for TAU policy row (512 Bool cases verified by `rfl`!). -/
@[inline] def tauHiPN (f1 f2 c1 c2 fx fy lx ly xy : Bool) : PN :=
  let c2v := c1 && c2
  let neg0 : Nat := if c2v then 7896 else 0
  if !xy then ⟨0, neg0⟩
  else
    let p1 : Nat := if fx && fy && c2v then 150000 else 0
    let cr : Nat := Nat.add (if fx && ly then 1 else 0) (if lx && fy then 1 else 0)
    -- ctv = (if c1 then (if f2 then -1 else 1) else 0) + (if c2 then (if f1 then -1 else 1) else 0)
    let ctvP : Nat := Nat.add (if c1 && !f2 then 1 else 0) (if c2 && !f1 then 1 else 0)
    let ctvN : Nat := Nat.add (if c1 && f2 then 1 else 0) (if c2 && f1 then 1 else 0)
    let p2 : Nat := Nat.mul 37500 (Nat.mul cr ctvP)
    let n2 : Nat := Nat.mul 37500 (Nat.mul cr ctvN)
    let lxy := lx && ly
    let t2pos := f1 == f2
    let p3 : Nat := if lxy && t2pos then 37500 else 0
    let n3 : Nat := if lxy && !t2pos then 37500 else 0
    ⟨Nat.add (Nat.add p1 p2) p3, Nat.add (Nat.add neg0 n2) n3⟩

theorem tauHiPN_toInt (f1 f2 c1 c2 fx fy lx ly xy : Bool) :
    (tauHiPN f1 f2 c1 c2 fx fy lx ly xy).toInt = tauHiInt f1 f2 c1 c2 fx fy lx ly xy := by
  cases f1 <;> cases f2 <;> cases c1 <;> cases c2 <;>
    cases fx <;> cases fy <;> cases lx <;> cases ly <;> cases xy <;> rfl

/-- Exact `Int` formula for PAD_4S2 HI policy row (`i ∈ {12, 13}`, `d0 = 1/2`, `eps = 3/100`). -/
def padHiInt (px py xy : Bool) : Int :=
  let dx2 : Int := 1 - 2 * b2i px
  let dy2 : Int := 1 - 2 * b2i py
  let num : Int := 1200 * b2i xy * b2i px * b2i py + 2500 * dx2 * dy2 + 9 + 150 * (dx2 + dy2)
  125 * num - 7896 * (4 * b2i px * b2i py)

/-- Pure-`PN` zero-`Int` evaluator for PAD_4S2 HI policy row (8 Bool cases verified by `rfl`!). -/
@[inline] def padHiPN (px py xy : Bool) : PN :=
  match px, py, xy with
  | false, false, _     => ⟨351125, 0⟩
  | false, true,  _     => ⟨0, 311375⟩
  | true,  false, _     => ⟨0, 311375⟩
  | true,  true,  false => ⟨244541, 0⟩
  | true,  true,  true  => ⟨394541, 0⟩

theorem padHiPN_toInt (px py xy : Bool) :
    (padHiPN px py xy).toInt = padHiInt px py xy := by
  cases px <;> cases py <;> cases xy <;> rfl

/-- Exact `Int` formula for EXACT_4S2 HI policy row (`i ∈ {1, 6, 7, 8}`). -/
def exact4s2HiInt (px py xy : Bool) : Int :=
  125 * (1200 * b2i xy * b2i px * b2i py) - 7896 * (4 * b2i px * b2i py)

@[inline] def exact4s2HiPN (px py xy : Bool) : PN :=
  if px && py then (if xy then ⟨118416, 0⟩ else ⟨0, 31584⟩) else PN.zero

theorem exact4s2HiPN_toInt (px py xy : Bool) :
    (exact4s2HiPN px py xy).toInt = exact4s2HiInt px py xy := by
  cases px <;> cases py <;> cases xy <;> rfl

/-- Exact `Int` formula for UniformHalf HI policy row (`i = 0`). -/
def unifHiInt (xy : Bool) : Int :=
  125 * (300 * b2i xy) - 7896

@[inline] def unifHiPN (xy : Bool) : PN :=
  if xy then ⟨29604, 0⟩ else ⟨0, 7896⟩

theorem unifHiPN_toInt (xy : Bool) : (unifHiPN xy).toInt = unifHiInt xy := by
  cases xy <;> rfl

/-- Exact `PN` evaluation of one PSD block contribution `wt * Q[fm[nrA], fm[nrB]]` (single `q.get` via `match`). -/
@[inline] def evalBlkPN (nf : Nat) (fm : NatTree) (q : PNMatTree)
    (wNeg : Bool) (wMag : Nat) (nrA nrB : Nat) : PN :=
  let a := fm.get nrA
  let c := fm.get nrB
  if Nat.blt a nf && Nat.blt c nf then
    match q.get a c with
    | (s, m) => if xor wNeg s then ⟨0, Nat.mul wMag m⟩ else ⟨Nat.mul wMag m, 0⟩
  else PN.zero

theorem evalBlkPN_toInt (nf : Nat) (fm : NatTree) (q : PNMatTree)
    (wNeg : Bool) (wMag : Nat) (nrA nrB : Nat) :
    (evalBlkPN nf fm q wNeg wMag nrA nrB).toInt =
      signMagToInt wNeg wMag * qAtPN nf q (fm.get nrA) (fm.get nrB) := by
  unfold evalBlkPN qAtPN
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

/-! ### 3. Unpacked `hiTheta` `Nat` Constants & Full HI Residual (`hiTotalInt` vs `hiTotalPN`) -/

def hiTh0 : Nat := 50566
def hiTh1 : Nat := 377305
def hiTh2 : Nat := 2122249
def hiTh3 : Nat := 879889272724
def hiTh4 : Nat := 7827441
def hiTh5 : Nat := 119634483559
def hiTh6 : Nat := 704152
def hiTh7 : Nat := 412052
def hiTh8 : Nat := 407647186
def hiTh9 : Nat := 1164863
def hiTh10 : Nat := 3927574
def hiTh11 : Nat := 4022299
def hiTh12 : Nat := 45973907
def hiTh13 : Nat := 2014123

-- Exact `Int` HI policy + PSD block formula for any edge predicate `E : α → α → Bool` and fixed root `r : α`!
noncomputable def hiPolSumGen {α : Type} (E : α → α → Bool) (r u a1 a2 x y : α) : Int :=
  (hiTh0 : Int) * unifHiInt (E x y) +
  (hiTh1 : Int) * exact4s2HiInt (!(E r x)) (!(E r y)) (E x y) +
  (hiTh2 : Int) * tauHiInt (E r a1) (E r a2) (!(E r a1)) (!(E r a2)) (E r x) (E r y) (!(E r x)) (!(E r y)) (E x y) +
  (hiTh3 : Int) * (if E r u then tauHiInt (E r a1) (E r a2) (!(E r a1) && !(E u a1)) (!(E r a2) && !(E u a2)) (E r x) (E r y) (!(E r x) && !(E u x)) (!(E r y) && !(E u y)) (E x y) else 0) +
  (hiTh4 : Int) * (if !(E r u) then tauHiInt (E r a1) (E r a2) (!(E r a1) && !(E u a1)) (!(E r a2) && !(E u a2)) (E r x) (E r y) (!(E r x) && !(E u x)) (!(E r y) && !(E u y)) (E x y) else 0) +
  (hiTh5 : Int) * (if E r u then tauHiInt (E u a1) (E u a2) (!(E r a1) && !(E u a1)) (!(E r a2) && !(E u a2)) (E u x) (E u y) (!(E r x) && !(E u x)) (!(E r y) && !(E u y)) (E x y) else 0) +
  (hiTh6 : Int) * (if !(E r u) then exact4s2HiInt (!(E u x)) (!(E u y)) (E x y) else 0) +
  (hiTh7 : Int) * (if E r u then exact4s2HiInt (!(E u x)) (!(E u y)) (E x y) else 0) +
  (hiTh8 : Int) * (if E u a1 && E u a2 then exact4s2HiInt (!(E u x)) (!(E u y)) (E x y) else 0) +
  (hiTh9 : Int) * (if !(E r u) then tauHiInt (E u a1) (E u a2) (!(E r a1) && !(E u a1)) (!(E r a2) && !(E u a2)) (E u x) (E u y) (!(E r x) && !(E u x)) (!(E r y) && !(E u y)) (E x y) else 0) +
  (hiTh10 : Int) * (if !(E r u) then tauHiInt (E r a1 && !(E u a1)) (E r a2 && !(E u a2)) (!(E r a1) && !(E u a1)) (!(E r a2) && !(E u a2)) (E r x && !(E u x)) (E r y && !(E u y)) (!(E r x) && !(E u x)) (!(E r y) && !(E u y)) (E x y) else 0) +
  (hiTh11 : Int) * (if !(E r u) then tauHiInt (E u a1 && !(E r a1)) (E u a2 && !(E r a2)) (!(E r a1) && !(E u a1)) (!(E r a2) && !(E u a2)) (E u x && !(E r x)) (E u y && !(E r y)) (!(E r x) && !(E u x)) (!(E r y) && !(E u y)) (E x y) else 0) +
  (hiTh12 : Int) * (if E r u && E a1 a2 && !(E r a1) && !(E r a2) && !(E u a1) && !(E u a2) then
                      padHiInt (!((E r x || E u x) && (E a1 x || E a2 x))) (!((E r y || E u y) && (E a1 y || E a2 y))) (E x y) else 0) +
  (hiTh13 : Int) * (if E r u && E u a1 && E a1 a2 && !(E r a1) && !(E r a2) && !(E u a2) then
                      padHiInt (!(E r x) && !(E a2 x)) (!(E r y) && !(E a2 y)) (E x y) else 0)

noncomputable def hiBlkSumGen {α : Type} (E : α → α → Bool) (r u a1 a2 x y : α) : Int :=
  let e0u := bN (E r u); let e0a1 := bN (E r a1); let eua1 := bN (E u a1)
  let e0a2 := bN (E r a2); let eua2 := bN (E u a2); let ea1a2 := bN (E a1 a2)
  let e0x := bN (E r x); let eux := bN (E u x); let ea1x := bN (E a1 x); let ea2x := bN (E a2 x)
  let e0y := bN (E r y); let euy := bN (E u y); let ea1y := bN (E a1 y); let ea2y := bN (E a2 y)
  let exy := bN (E x y)
  let m3 := Nat.add e0u (Nat.add (Nat.mul 2 e0a1) (Nat.mul 4 eua1))
  let m4 := Nat.add e0u (Nat.add (Nat.mul 2 e0a1) (Nat.add (Nat.mul 4 e0a2) (Nat.add (Nat.mul 8 eua1) (Nat.add (Nat.mul 16 eua2) (Nat.mul 32 ea1a2)))))
  let w1y : Int := 250 * b2i (E r y) - 91
  let w2y : Int := 125 - 250 * b2i (E r y)
  let w3y : Int := 250 * b2i (E r y) - 250 * b2i (E u y)
  let w1a2 : Int := 250 * b2i (E r a2) - 91
  let w3a2 : Int := 250 * b2i (E r a2) - 250 * b2i (E u a2)
  let nr1A := m3
  let nr1B := Nat.add e0a2 (Nat.add (Nat.mul 2 e0x) (Nat.mul 4 ea2x))
  let nr21A := Nat.add e0a1 (Nat.mul 2 eua1)
  let nr21B := Nat.add e0x (Nat.mul 2 eux)
  let nr22A := Nat.add nr21A (Nat.add (Nat.mul 4 e0a2) (Nat.add (Nat.mul 8 eua2) (Nat.mul 16 ea1a2)))
  let nr22B := Nat.add nr21B (Nat.add (Nat.mul 4 e0y) (Nat.add (Nat.mul 8 euy) (Nat.mul 16 exy)))
  let nr3A := Nat.add e0a2 (Nat.add (Nat.mul 2 eua2) (Nat.mul 4 ea1a2))
  let nr3B := Nat.add e0x (Nat.add (Nat.mul 2 eux) (Nat.mul 4 ea1x))
  let nr4A := Nat.add e0x (Nat.add (Nat.mul 2 eux) (Nat.add (Nat.mul 4 ea1x) (Nat.mul 8 ea2x)))
  let nr4B := Nat.add e0y (Nat.add (Nat.mul 2 euy) (Nat.add (Nat.mul 4 ea1y) (Nat.mul 8 ea2y)))
  let b_k1 :=
    250 * qAtPN 5 hiQ_0 (hiFM_0.get nr1A) (hiFM_0.get nr1B) +
    (w1y * qAtPN 5 hiQ_1 (hiFM_1.get nr1A) (hiFM_1.get nr1B) +
     w2y * qAtPN 5 hiQ_2 (hiFM_2.get nr1A) (hiFM_2.get nr1B))
  let b_k2 :=
    (if !(E r u) then
      250 * qAtPN 15 hiQ_3 (hiFM_3.get nr22A) (hiFM_3.get nr22B) +
      (w1a2 * qAtPN 4 hiQ_4 (hiFM_4.get nr21A) (hiFM_4.get nr21B) +
       w3a2 * qAtPN 4 hiQ_5 (hiFM_5.get nr21A) (hiFM_5.get nr21B))
    else
      250 * qAtPN 10 hiQ_6 (hiFM_6.get nr22A) (hiFM_6.get nr22B) +
      (w1a2 * qAtPN 3 hiQ_7 (hiFM_7.get nr21A) (hiFM_7.get nr21B) +
       w3a2 * qAtPN 3 hiQ_8 (hiFM_8.get nr21A) (hiFM_8.get nr21B)))
  let b_k3 :=
    (if Nat.beq m3 0 then 250 * qAtPN 8 hiQ_9 (hiFM_9.get nr3A) (hiFM_9.get nr3B) + (w1y * qAtPN 8 hiQ_10 (hiFM_10.get nr3A) (hiFM_10.get nr3B) + w3y * qAtPN 8 hiQ_11 (hiFM_11.get nr3A) (hiFM_11.get nr3B))
     else if Nat.beq m3 1 then 250 * qAtPN 6 hiQ_12 (hiFM_12.get nr3A) (hiFM_12.get nr3B) + (w1y * qAtPN 6 hiQ_13 (hiFM_13.get nr3A) (hiFM_13.get nr3B) + w3y * qAtPN 6 hiQ_14 (hiFM_14.get nr3A) (hiFM_14.get nr3B))
     else if Nat.beq m3 3 then 250 * qAtPN 5 hiQ_15 (hiFM_15.get nr3A) (hiFM_15.get nr3B) + (w1y * qAtPN 5 hiQ_16 (hiFM_16.get nr3A) (hiFM_16.get nr3B) + w3y * qAtPN 5 hiQ_17 (hiFM_17.get nr3A) (hiFM_17.get nr3B))
     else if Nat.beq m3 4 then 250 * qAtPN 6 hiQ_18 (hiFM_18.get nr3A) (hiFM_18.get nr3B) + (w1y * qAtPN 6 hiQ_19 (hiFM_19.get nr3A) (hiFM_19.get nr3B) + w3y * qAtPN 6 hiQ_20 (hiFM_20.get nr3A) (hiFM_20.get nr3B))
     else if Nat.beq m3 5 then 250 * qAtPN 5 hiQ_21 (hiFM_21.get nr3A) (hiFM_21.get nr3B) + (w1y * qAtPN 5 hiQ_22 (hiFM_22.get nr3A) (hiFM_22.get nr3B) + w3y * qAtPN 5 hiQ_23 (hiFM_23.get nr3A) (hiFM_23.get nr3B))
     else 0)
  let b_k4 :=
    250 *
    (if Nat.beq m4 0 then qAtPN 16 hiQ_24 (hiFM_24.get nr4A) (hiFM_24.get nr4B)
     else if Nat.beq m4 1 then qAtPN 12 hiQ_25 (hiFM_25.get nr4A) (hiFM_25.get nr4B)
     else if Nat.beq m4 3 then qAtPN 10 hiQ_26 (hiFM_26.get nr4A) (hiFM_26.get nr4B)
     else if Nat.beq m4 7 then qAtPN 9 hiQ_27 (hiFM_27.get nr4A) (hiFM_27.get nr4B)
     else if Nat.beq m4 8 then qAtPN 12 hiQ_28 (hiFM_28.get nr4A) (hiFM_28.get nr4B)
     else if Nat.beq m4 9 then qAtPN 10 hiQ_29 (hiFM_29.get nr4A) (hiFM_29.get nr4B)
     else if Nat.beq m4 12 then qAtPN 9 hiQ_30 (hiFM_30.get nr4A) (hiFM_30.get nr4B)
     else if Nat.beq m4 13 then qAtPN 8 hiQ_31 (hiFM_31.get nr4A) (hiFM_31.get nr4B)
     else if Nat.beq m4 24 then qAtPN 10 hiQ_32 (hiFM_32.get nr4A) (hiFM_32.get nr4B)
     else if Nat.beq m4 25 then qAtPN 9 hiQ_33 (hiFM_33.get nr4A) (hiFM_33.get nr4B)
     else if Nat.beq m4 26 then qAtPN 8 hiQ_34 (hiFM_34.get nr4A) (hiFM_34.get nr4B)
     else if Nat.beq m4 30 then qAtPN 7 hiQ_35 (hiFM_35.get nr4A) (hiFM_35.get nr4B)
     else 0)
  (b_k1 + b_k2) + (b_k3 + b_k4)

noncomputable def hiTotalGen {α : Type} (E : α → α → Bool) (r u a1 a2 x y : α) : Int :=
  hiPolSumGen E r u a1 a2 x y + 1200 * hiBlkSumGen E r u a1 a2 x y

-- Weight helpers in sign-magnitude form (0 `Int` ops!)
@[inline] def w1SM (b : Bool) : Bool × Nat := if b then (false, 159) else (true, 91)
@[inline] def w2SM (b : Bool) : Bool × Nat := if b then (true, 125) else (false, 125)
@[inline] def w3SM (br bu : Bool) : Bool × Nat :=
  if br then (if bu then (false, 0) else (false, 250))
  else (if bu then (true, 250) else (false, 0))

theorem w1SM_toInt (b : Bool) : signMagToInt (w1SM b).1 (w1SM b).2 = 250 * b2i b - 91 := by cases b <;> rfl
theorem w2SM_toInt (b : Bool) : signMagToInt (w2SM b).1 (w2SM b).2 = 125 - 250 * b2i b := by cases b <;> rfl
theorem w3SM_toInt (br bu : Bool) : signMagToInt (w3SM br bu).1 (w3SM br bu).2 = 250 * b2i br - 250 * b2i bu := by
  cases br <;> cases bu <;> rfl

/-- Pure-`PN` fast HI evaluator (ZERO `Int` inside the `120`-perm loop!). -/
def hiPolSumPN (g : G6) (u a1 a2 x y : V6) : PN :=
  let b_xy := g.ed x y; let b_rx := g.ed .v0 x; let b_ry := g.ed .v0 y
  let b_ra1 := g.ed .v0 a1; let b_ra2 := g.ed .v0 a2; let b_ux := g.ed u x; let b_uy := g.ed u y
  let b_ua1 := g.ed u a1; let b_ua2 := g.ed u a2; let b_ru := g.ed .v0 u
  let b_a1x := g.ed a1 x; let b_a1y := g.ed a1 y; let b_a2x := g.ed a2 x; let b_a2y := g.ed a2 y
  let b_a1a2 := g.ed a1 a2
  let c1u := !b_ra1 && !b_ua1; let c2u := !b_ra2 && !b_ua2
  let lxu := !b_rx && !b_ux; let lyu := !b_ry && !b_uy
  let p0 := (unifHiPN b_xy).scaleNat hiTh0
  let p1 := (exact4s2HiPN (!b_rx) (!b_ry) b_xy).scaleNat hiTh1
  let p2 := (tauHiPN b_ra1 b_ra2 (!b_ra1) (!b_ra2) b_rx b_ry (!b_rx) (!b_ry) b_xy).scaleNat hiTh2
  let p3 := if b_ru then (tauHiPN b_ra1 b_ra2 c1u c2u b_rx b_ry lxu lyu b_xy).scaleNat hiTh3 else PN.zero
  let p4 := if !b_ru then (tauHiPN b_ra1 b_ra2 c1u c2u b_rx b_ry lxu lyu b_xy).scaleNat hiTh4 else PN.zero
  let p5 := if b_ru then (tauHiPN b_ua1 b_ua2 c1u c2u b_ux b_uy lxu lyu b_xy).scaleNat hiTh5 else PN.zero
  let p6 := if !b_ru then (exact4s2HiPN (!b_ux) (!b_uy) b_xy).scaleNat hiTh6 else PN.zero
  let p7 := if b_ru then (exact4s2HiPN (!b_ux) (!b_uy) b_xy).scaleNat hiTh7 else PN.zero
  let p8 := if b_ua1 && b_ua2 then (exact4s2HiPN (!b_ux) (!b_uy) b_xy).scaleNat hiTh8 else PN.zero
  let p9 := if !b_ru then (tauHiPN b_ua1 b_ua2 c1u c2u b_ux b_uy lxu lyu b_xy).scaleNat hiTh9 else PN.zero
  let p10 := if !b_ru then (tauHiPN (b_ra1 && !b_ua1) (b_ra2 && !b_ua2) c1u c2u (b_rx && !b_ux) (b_ry && !b_uy) lxu lyu b_xy).scaleNat hiTh10 else PN.zero
  let p11 := if !b_ru then (tauHiPN (b_ua1 && !b_ra1) (b_ua2 && !b_ra2) c1u c2u (b_ux && !b_rx) (b_uy && !b_ry) lxu lyu b_xy).scaleNat hiTh11 else PN.zero
  let p12 := if b_ru && b_a1a2 && !b_ra1 && !b_ra2 && !b_ua1 && !b_ua2 then
               (padHiPN (!((b_rx || b_ux) && (b_a1x || b_a2x))) (!((b_ry || b_uy) && (b_a1y || b_a2y))) b_xy).scaleNat hiTh12 else PN.zero
  let p13 := if b_ru && b_ua1 && b_a1a2 && !b_ra1 && !b_ra2 && !b_ua2 then
               (padHiPN (!b_rx && !b_a2x) (!b_ry && !b_a2y) b_xy).scaleNat hiTh13 else PN.zero
  p0.add p1 |>.add p2 |>.add p3 |>.add p4 |>.add p5 |>.add p6 |>.add p7
    |>.add p8 |>.add p9 |>.add p10 |>.add p11 |>.add p12 |>.add p13

def hiBlkSumPN (g : G6) (u a1 a2 x y : V6) : PN :=
  let b_ru := g.ed .v0 u; let b_ra2 := g.ed .v0 a2; let b_ua2 := g.ed u a2
  let b_ry := g.ed .v0 y; let b_uy := g.ed u y
  let e0u := bN b_ru; let e0a1 := bN (g.ed .v0 a1); let eua1 := bN (g.ed u a1)
  let e0a2 := bN b_ra2; let eua2 := bN b_ua2; let ea1a2 := bN (g.ed a1 a2)
  let e0x := bN (g.ed .v0 x); let eux := bN (g.ed u x); let ea1x := bN (g.ed a1 x); let ea2x := bN (g.ed a2 x)
  let e0y := bN b_ry; let euy := bN b_uy; let ea1y := bN (g.ed a1 y); let ea2y := bN (g.ed a2 y)
  let exy := bN (g.ed x y)
  let m3 := Nat.add e0u (Nat.add (Nat.mul 2 e0a1) (Nat.mul 4 eua1))
  let m4 := Nat.add e0u (Nat.add (Nat.mul 2 e0a1) (Nat.add (Nat.mul 4 e0a2) (Nat.add (Nat.mul 8 eua1) (Nat.add (Nat.mul 16 eua2) (Nat.mul 32 ea1a2)))))
  let w1y := w1SM b_ry; let w2y := w2SM b_ry; let w3y := w3SM b_ry b_uy
  let w1a2 := w1SM b_ra2; let w3a2 := w3SM b_ra2 b_ua2
  let nr1A := m3
  let nr1B := Nat.add e0a2 (Nat.add (Nat.mul 2 e0x) (Nat.mul 4 ea2x))
  let nr21A := Nat.add e0a1 (Nat.mul 2 eua1)
  let nr21B := Nat.add e0x (Nat.mul 2 eux)
  let nr22A := Nat.add nr21A (Nat.add (Nat.mul 4 e0a2) (Nat.add (Nat.mul 8 eua2) (Nat.mul 16 ea1a2)))
  let nr22B := Nat.add nr21B (Nat.add (Nat.mul 4 e0y) (Nat.add (Nat.mul 8 euy) (Nat.mul 16 exy)))
  let nr3A := Nat.add e0a2 (Nat.add (Nat.mul 2 eua2) (Nat.mul 4 ea1a2))
  let nr3B := Nat.add e0x (Nat.add (Nat.mul 2 eux) (Nat.mul 4 ea1x))
  let nr4A := Nat.add e0x (Nat.add (Nat.mul 2 eux) (Nat.add (Nat.mul 4 ea1x) (Nat.mul 8 ea2x)))
  let nr4B := Nat.add e0y (Nat.add (Nat.mul 2 euy) (Nat.add (Nat.mul 4 ea1y) (Nat.mul 8 ea2y)))
  let b_k1 :=
    (evalBlkPN 5 hiFM_0 hiQ_0 false 250 nr1A nr1B).add
      ((evalBlkPN 5 hiFM_1 hiQ_1 w1y.1 w1y.2 nr1A nr1B).add
       (evalBlkPN 5 hiFM_2 hiQ_2 w2y.1 w2y.2 nr1A nr1B))
  let b_k2 :=
    if !b_ru then
      (evalBlkPN 15 hiFM_3 hiQ_3 false 250 nr22A nr22B).add
        ((evalBlkPN 4 hiFM_4 hiQ_4 w1a2.1 w1a2.2 nr21A nr21B).add
         (evalBlkPN 4 hiFM_5 hiQ_5 w3a2.1 w3a2.2 nr21A nr21B))
    else
      (evalBlkPN 10 hiFM_6 hiQ_6 false 250 nr22A nr22B).add
        ((evalBlkPN 3 hiFM_7 hiQ_7 w1a2.1 w1a2.2 nr21A nr21B).add
         (evalBlkPN 3 hiFM_8 hiQ_8 w3a2.1 w3a2.2 nr21A nr21B))
  let b_k3 :=
    if Nat.beq m3 0 then
      (evalBlkPN 8 hiFM_9 hiQ_9 false 250 nr3A nr3B).add ((evalBlkPN 8 hiFM_10 hiQ_10 w1y.1 w1y.2 nr3A nr3B).add (evalBlkPN 8 hiFM_11 hiQ_11 w3y.1 w3y.2 nr3A nr3B))
    else if Nat.beq m3 1 then
      (evalBlkPN 6 hiFM_12 hiQ_12 false 250 nr3A nr3B).add ((evalBlkPN 6 hiFM_13 hiQ_13 w1y.1 w1y.2 nr3A nr3B).add (evalBlkPN 6 hiFM_14 hiQ_14 w3y.1 w3y.2 nr3A nr3B))
    else if Nat.beq m3 3 then
      (evalBlkPN 5 hiFM_15 hiQ_15 false 250 nr3A nr3B).add ((evalBlkPN 5 hiFM_16 hiQ_16 w1y.1 w1y.2 nr3A nr3B).add (evalBlkPN 5 hiFM_17 hiQ_17 w3y.1 w3y.2 nr3A nr3B))
    else if Nat.beq m3 4 then
      (evalBlkPN 6 hiFM_18 hiQ_18 false 250 nr3A nr3B).add ((evalBlkPN 6 hiFM_19 hiQ_19 w1y.1 w1y.2 nr3A nr3B).add (evalBlkPN 6 hiFM_20 hiQ_20 w3y.1 w3y.2 nr3A nr3B))
    else if Nat.beq m3 5 then
      (evalBlkPN 5 hiFM_21 hiQ_21 false 250 nr3A nr3B).add ((evalBlkPN 5 hiFM_22 hiQ_22 w1y.1 w1y.2 nr3A nr3B).add (evalBlkPN 5 hiFM_23 hiQ_23 w3y.1 w3y.2 nr3A nr3B))
    else PN.zero
  let b_k4 :=
    (if Nat.beq m4 0 then evalBlkPN 16 hiFM_24 hiQ_24 false 1 nr4A nr4B
     else if Nat.beq m4 1 then evalBlkPN 12 hiFM_25 hiQ_25 false 1 nr4A nr4B
     else if Nat.beq m4 3 then evalBlkPN 10 hiFM_26 hiQ_26 false 1 nr4A nr4B
     else if Nat.beq m4 7 then evalBlkPN 9 hiFM_27 hiQ_27 false 1 nr4A nr4B
     else if Nat.beq m4 8 then evalBlkPN 12 hiFM_28 hiQ_28 false 1 nr4A nr4B
     else if Nat.beq m4 9 then evalBlkPN 10 hiFM_29 hiQ_29 false 1 nr4A nr4B
     else if Nat.beq m4 12 then evalBlkPN 9 hiFM_30 hiQ_30 false 1 nr4A nr4B
     else if Nat.beq m4 13 then evalBlkPN 8 hiFM_31 hiQ_31 false 1 nr4A nr4B
     else if Nat.beq m4 24 then evalBlkPN 10 hiFM_32 hiQ_32 false 1 nr4A nr4B
     else if Nat.beq m4 25 then evalBlkPN 9 hiFM_33 hiQ_33 false 1 nr4A nr4B
     else if Nat.beq m4 26 then evalBlkPN 8 hiFM_34 hiQ_34 false 1 nr4A nr4B
     else if Nat.beq m4 30 then evalBlkPN 7 hiFM_35 hiQ_35 false 1 nr4A nr4B
     else PN.zero).scaleNat 250
  (b_k1.add b_k2).add (b_k3.add b_k4)

def hiTotalPN (g : G6) (u a1 a2 x y : V6) : PN :=
  (hiPolSumPN g u a1 a2 x y).add ((hiBlkSumPN g u a1 a2 x y).scaleNat 1200)

private theorem if_scaleNat_toInt (c : Bool) (k : Nat) (x : PN) :
    (if c then x.scaleNat k else PN.zero).toInt = (k : Int) * (if c then x.toInt else 0) := by
  cases c <;> simp [PN.toInt_scaleNat, PN.toInt_zero]

theorem hiPolSumPN_toInt (g : G6) (u a1 a2 x y : V6) :
    (hiPolSumPN g u a1 a2 x y).toInt = hiPolSumGen g.ed .v0 u a1 a2 x y := by
  unfold hiPolSumPN hiPolSumGen
  simp only [PN.toInt_add, PN.toInt_scaleNat, if_scaleNat_toInt,
    unifHiPN_toInt, exact4s2HiPN_toInt, tauHiPN_toInt, padHiPN_toInt]

private theorem ite_evalBlk_toInt (c : Bool) (p q : PN) :
    (if c then p else q).toInt = if c then p.toInt else q.toInt := by
  cases c <;> rfl

private theorem evalBlkPN_250_toInt (nf : Nat) (fm : NatTree) (q : PNMatTree) (nrA nrB : Nat) :
    (evalBlkPN nf fm q false 250 nrA nrB).toInt = 250 * qAtPN nf q (fm.get nrA) (fm.get nrB) := by
  rw [evalBlkPN_toInt]; rfl

private theorem evalBlkPN_1_toInt (nf : Nat) (fm : NatTree) (q : PNMatTree) (nrA nrB : Nat) :
    (evalBlkPN nf fm q false 1 nrA nrB).toInt = qAtPN nf q (fm.get nrA) (fm.get nrB) := by
  rw [evalBlkPN_toInt]; exact Int.one_mul _

theorem hiBlkSumPN_toInt (g : G6) (u a1 a2 x y : V6) :
    (hiBlkSumPN g u a1 a2 x y).toInt = hiBlkSumGen g.ed .v0 u a1 a2 x y := by
  have hs250 : signMagToInt false 250 = 250 := rfl
  have hs1 : signMagToInt false 1 = 1 := rfl
  have h250c : ((250 : Nat) : Int) = 250 := rfl
  unfold hiBlkSumPN hiBlkSumGen
  simp only [PN.toInt_add, PN.toInt_scaleNat, ite_evalBlk_toInt, evalBlkPN_toInt,
    w1SM_toInt, w2SM_toInt, w3SM_toInt, hs250, hs1, h250c, Int.one_mul, PN.toInt_zero]

theorem hiTotalPN_toInt (g : G6) (u a1 a2 x y : V6) :
    (hiTotalPN g u a1 a2 x y).toInt = hiTotalGen g.ed .v0 u a1 a2 x y := by
  unfold hiTotalPN hiTotalGen
  rw [PN.toInt_add, PN.toInt_scaleNat, hiPolSumPN_toInt, hiBlkSumPN_toInt]
  rfl

/-! ### 4. Fast `sumPerm5PN` & Exact Equivalence to `sumAllPerm 5` -/

def sumPerm5Go2 (f : V6 → V6 → V6 → V6 → V6 → PN) (u a1 a2 : V6) : List V6 → PN
  | [x, y] => (f u a1 a2 x y).add (f u a1 a2 y x)
  | _ => PN.zero

def sumPerm5Go3 (f : V6 → V6 → V6 → V6 → V6 → PN) (u a1 : V6) : List V6 → PN
  | [a, b, c] => ((sumPerm5Go2 f u a1 a [b, c]).add (sumPerm5Go2 f u a1 b [a, c])).add (sumPerm5Go2 f u a1 c [a, b])
  | _ => PN.zero

def sumPerm5Go4 (f : V6 → V6 → V6 → V6 → V6 → PN) (u : V6) : List V6 → PN
  | [a, b, c, d] =>
    (((sumPerm5Go3 f u a [b, c, d]).add (sumPerm5Go3 f u b [a, c, d])).add
      (sumPerm5Go3 f u c [a, b, d])).add (sumPerm5Go3 f u d [a, b, c])
  | _ => PN.zero

def sumPerm5PN (f : V6 → V6 → V6 → V6 → V6 → PN) : PN :=
  ((((sumPerm5Go4 f .v1 [.v2,.v3,.v4,.v5]).add (sumPerm5Go4 f .v2 [.v1,.v3,.v4,.v5])).add
     (sumPerm5Go4 f .v3 [.v1,.v2,.v4,.v5])).add (sumPerm5Go4 f .v4 [.v1,.v2,.v3,.v5])).add
     (sumPerm5Go4 f .v5 [.v1,.v2,.v3,.v4])

def fin5ToV6Succ (i : Fin 5) : V6 :=
  match i.val with
  | 0 => .v1 | 1 => .v2 | 2 => .v3 | 3 => .v4 | _ => .v5

private theorem sumPermListAux_2 {m : Nat} (a b : Fin m) (hab : a ≠ b) (g : (Fin 2 → Fin m) → Int) :
    sumPermListAux 2 [a, b] g = g (consFin a (consFin b Fin.elim0)) + g (consFin b (consFin a Fin.elim0)) := by
  have h1 : ([a, b].erase a) = [b] := by simp
  have h2 : ([a, b].erase b) = [a] := by
    have hne : ¬ (a == b) = true := by simp [hab]
    simp [List.erase_cons_tail hne]
  simp only [sumPermListAux, List.foldl, h1, h2, List.erase_cons_head, Int.zero_add]

private theorem sumPermListAux_3 {m : Nat} (a b c : Fin m) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (g : (Fin 3 → Fin m) → Int) :
    sumPermListAux 3 [a, b, c] g =
      sumPermListAux 2 [b, c] (fun t => g (consFin a t)) +
      sumPermListAux 2 [a, c] (fun t => g (consFin b t)) +
      sumPermListAux 2 [a, b] (fun t => g (consFin c t)) := by
  have h1 : ([a, b, c].erase a) = [b, c] := by simp
  have h2 : ([a, b, c].erase b) = [a, c] := by
    have hne : ¬ (a == b) = true := by simp [hab]
    simp [List.erase_cons_tail hne]
  have h3 : ([a, b, c].erase c) = [a, b] := by
    have hne1 : ¬ (a == c) = true := by simp [hac]
    have hne2 : ¬ (b == c) = true := by simp [hbc]
    simp [List.erase_cons_tail hne1, List.erase_cons_tail hne2]
  simp only [sumPermListAux, List.foldl, h1, h2, h3, Int.zero_add]

private theorem sumPermListAux_4 {m : Nat} (a b c d : Fin m)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (g : (Fin 4 → Fin m) → Int) :
    sumPermListAux 4 [a, b, c, d] g =
      sumPermListAux 3 [b, c, d] (fun t => g (consFin a t)) +
      sumPermListAux 3 [a, c, d] (fun t => g (consFin b t)) +
      sumPermListAux 3 [a, b, d] (fun t => g (consFin c t)) +
      sumPermListAux 3 [a, b, c] (fun t => g (consFin d t)) := by
  have h1 : ([a, b, c, d].erase a) = [b, c, d] := by simp
  have h2 : ([a, b, c, d].erase b) = [a, c, d] := by
    have hne : ¬ (a == b) = true := by simp [hab]
    simp [List.erase_cons_tail hne]
  have h3 : ([a, b, c, d].erase c) = [a, b, d] := by
    have hne1 : ¬ (a == c) = true := by simp [hac]
    have hne2 : ¬ (b == c) = true := by simp [hbc]
    simp [List.erase_cons_tail hne1, List.erase_cons_tail hne2]
  have h4 : ([a, b, c, d].erase d) = [a, b, c] := by
    have hne1 : ¬ (a == d) = true := by simp [had]
    have hne2 : ¬ (b == d) = true := by simp [hbd]
    have hne3 : ¬ (c == d) = true := by simp [hcd]
    simp [List.erase_cons_tail hne1, List.erase_cons_tail hne2, List.erase_cons_tail hne3]
  simp only [sumPermListAux, List.foldl, h1, h2, h3, h4, Int.zero_add]

private theorem go2_eq (f : V6 → V6 → V6 → V6 → V6 → PN) (u a1 a2 x y : Fin 5) (hxy : x ≠ y) :
    (sumPerm5Go2 f (fin5ToV6Succ u) (fin5ToV6Succ a1) (fin5ToV6Succ a2) [fin5ToV6Succ x, fin5ToV6Succ y]).toInt =
    sumPermListAux 2 [x, y] (fun t =>
      (f (fin5ToV6Succ u) (fin5ToV6Succ a1) (fin5ToV6Succ a2) (fin5ToV6Succ (t 0)) (fin5ToV6Succ (t 1))).toInt) := by
  rw [sumPermListAux_2 x y hxy]
  simp [sumPerm5Go2, PN.toInt_add, consFin]

private theorem go3_eq (f : V6 → V6 → V6 → V6 → V6 → PN) (u a1 a b c : Fin 5)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    (sumPerm5Go3 f (fin5ToV6Succ u) (fin5ToV6Succ a1) [fin5ToV6Succ a, fin5ToV6Succ b, fin5ToV6Succ c]).toInt =
    sumPermListAux 3 [a, b, c] (fun t =>
      (f (fin5ToV6Succ u) (fin5ToV6Succ a1) (fin5ToV6Succ (t 0)) (fin5ToV6Succ (t 1)) (fin5ToV6Succ (t 2))).toInt) := by
  rw [sumPermListAux_3 a b c hab hac hbc]
  simp only [sumPerm5Go3, PN.toInt_add]
  rw [go2_eq f u a1 a b c hbc, go2_eq f u a1 b a c hac, go2_eq f u a1 c a b hab]
  rfl

private theorem go4_eq (f : V6 → V6 → V6 → V6 → V6 → PN) (u a b c d : Fin 5)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    (sumPerm5Go4 f (fin5ToV6Succ u) [fin5ToV6Succ a, fin5ToV6Succ b, fin5ToV6Succ c, fin5ToV6Succ d]).toInt =
    sumPermListAux 4 [a, b, c, d] (fun t =>
      (f (fin5ToV6Succ u) (fin5ToV6Succ (t 0)) (fin5ToV6Succ (t 1)) (fin5ToV6Succ (t 2)) (fin5ToV6Succ (t 3))).toInt) := by
  rw [sumPermListAux_4 a b c d hab hac had hbc hbd hcd]
  simp only [sumPerm5Go4, PN.toInt_add]
  rw [go3_eq f u a b c d hbc hbd hcd, go3_eq f u b a c d hac had hcd,
      go3_eq f u c a b d hab had hbd, go3_eq f u d a b c hab hac hbc]
  rfl

private theorem fin5_val_cases (k : Fin 5) :
    k.val = 0 ∨ k.val = 1 ∨ k.val = 2 ∨ k.val = 3 ∨ k.val = 4 := by
  rcases k with ⟨v, hv⟩; omega

private theorem add5_rev (a b c d e : Int) :
    a + b + c + d + e = e + d + c + b + a := by omega

theorem sumPerm5PN_toInt_eq_sumAllPerm (f : V6 → V6 → V6 → V6 → V6 → PN) :
    (sumPerm5PN f).toInt =
      sumAllPerm 5 (fun p => (f (fin5ToV6Succ (p 0)) (fin5ToV6Succ (p 1))
        (fin5ToV6Succ (p 2)) (fin5ToV6Succ (p 3)) (fin5ToV6Succ (p 4))).toInt) := by
  rw [sumAllPerm_eq_sumPermList 5]
  let i0 : Fin 5 := ⟨0, by omega⟩
  let i1 : Fin 5 := ⟨1, by omega⟩
  let i2 : Fin 5 := ⟨2, by omega⟩
  let i3 : Fin 5 := ⟨3, by omega⟩
  let i4 : Fin 5 := ⟨4, by omega⟩
  have hfl : finList 5 = [i4, i3, i2, i1, i0] := rfl
  have he4 : ([i4, i3, i2, i1, i0].erase i4) = [i3, i2, i1, i0] := rfl
  have he3 : ([i4, i3, i2, i1, i0].erase i3) = [i4, i2, i1, i0] := rfl
  have he2 : ([i4, i3, i2, i1, i0].erase i2) = [i4, i3, i1, i0] := rfl
  have he1 : ([i4, i3, i2, i1, i0].erase i1) = [i4, i3, i2, i0] := rfl
  have he0 : ([i4, i3, i2, i1, i0].erase i0) = [i4, i3, i2, i1] := rfl
  have hperm4 : ∀ (xs ys : List (Fin 5)), xs.Nodup → ys.Nodup → (∀ z, z ∈ xs ↔ z ∈ ys) →
      ∀ g : (Fin 4 → Fin 5) → Int, sumPermListAux 4 xs g = sumPermListAux 4 ys g := by
    intro xs ys hnx hny hiff g
    rw [sumPermListAux_eq 4 xs hnx g, sumPermListAux_eq 4 ys hny g]
    apply sumTuple_congr; intro t
    have hEq : (∀ i : Fin 4, t i ∈ xs) ↔ (∀ i : Fin 4, t i ∈ ys) :=
      ⟨fun h i => (hiff (t i)).mp (h i), fun h i => (hiff (t i)).mpr (h i)⟩
    by_cases hc : (∀ a b : Fin 4, t a = t b → a = b) ∧ (∀ i : Fin 4, t i ∈ xs)
    · rw [if_pos hc, if_pos ⟨hc.1, hEq.mp hc.2⟩]
    · rw [if_neg hc, if_neg (fun h => hc ⟨h.1, hEq.mpr h.2⟩)]
  have hg0 := go4_eq f i0 i1 i2 i3 i4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hg1 := go4_eq f i1 i0 i2 i3 i4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hg2 := go4_eq f i2 i0 i1 i3 i4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hg3 := go4_eq f i3 i0 i1 i2 i4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hg4 := go4_eq f i4 i0 i1 i2 i3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have h5 : ∀ (xs ys : List (Fin 5)),
      (i0 ∈ xs ↔ i0 ∈ ys) → (i1 ∈ xs ↔ i1 ∈ ys) → (i2 ∈ xs ↔ i2 ∈ ys) →
      (i3 ∈ xs ↔ i3 ∈ ys) → (i4 ∈ xs ↔ i4 ∈ ys) → (∀ z : Fin 5, z ∈ xs ↔ z ∈ ys) := by
    intro xs ys h0 h1 h2 h3 h4 z
    have hv5 := fin5_val_cases z
    rcases z with ⟨v, hv⟩; dsimp only at hv5
    rcases hv5 with rfl | rfl | rfl | rfl | rfl
    · exact h0
    · exact h1
    · exact h2
    · exact h3
    · exact h4
  have hr0 := hperm4 [i1, i2, i3, i4] [i4, i3, i2, i1] (by decide) (by decide) (h5 _ _ (by decide) (by decide) (by decide) (by decide) (by decide))
  have hr1 := hperm4 [i0, i2, i3, i4] [i4, i3, i2, i0] (by decide) (by decide) (h5 _ _ (by decide) (by decide) (by decide) (by decide) (by decide))
  have hr2 := hperm4 [i0, i1, i3, i4] [i4, i3, i1, i0] (by decide) (by decide) (h5 _ _ (by decide) (by decide) (by decide) (by decide) (by decide))
  have hr3 := hperm4 [i0, i1, i2, i4] [i4, i2, i1, i0] (by decide) (by decide) (h5 _ _ (by decide) (by decide) (by decide) (by decide) (by decide))
  have hr4 := hperm4 [i0, i1, i2, i3] [i3, i2, i1, i0] (by decide) (by decide) (h5 _ _ (by decide) (by decide) (by decide) (by decide) (by decide))
  have hstep5 : ∀ (xs : List (Fin 5)) (g : (Fin 5 → Fin 5) → Int),
      sumPermListAux 5 xs g = xs.foldl (fun acc x => acc + sumPermListAux 4 (xs.erase x) (fun t => g (consFin x t))) 0 :=
    fun _ _ => rfl
  unfold sumPermList
  rw [hfl, hstep5]
  simp only [List.foldl, he4, he3, he2, he1, he0, Int.zero_add]
  unfold sumPerm5PN
  simp only [PN.toInt_add]
  change (sumPerm5Go4 f (fin5ToV6Succ i0) [fin5ToV6Succ i1, fin5ToV6Succ i2, fin5ToV6Succ i3, fin5ToV6Succ i4]).toInt +
         (sumPerm5Go4 f (fin5ToV6Succ i1) [fin5ToV6Succ i0, fin5ToV6Succ i2, fin5ToV6Succ i3, fin5ToV6Succ i4]).toInt +
         (sumPerm5Go4 f (fin5ToV6Succ i2) [fin5ToV6Succ i0, fin5ToV6Succ i1, fin5ToV6Succ i3, fin5ToV6Succ i4]).toInt +
         (sumPerm5Go4 f (fin5ToV6Succ i3) [fin5ToV6Succ i0, fin5ToV6Succ i1, fin5ToV6Succ i2, fin5ToV6Succ i4]).toInt +
         (sumPerm5Go4 f (fin5ToV6Succ i4) [fin5ToV6Succ i0, fin5ToV6Succ i1, fin5ToV6Succ i2, fin5ToV6Succ i3]).toInt = _
  rw [hg0, hg1, hg2, hg3, hg4, hr0, hr1, hr2, hr3, hr4]
  exact add5_rev _ _ _ _ _

/-- Pure-kernel predicate checking strict negativity of canonical HI model `em`. -/
def hiModelNeg (em : Nat) : Bool :=
  (sumPerm5PN (hiTotalPN (g6OfMask em))).isNeg

theorem hiModelNeg_sound (em : Nat) (h : hiModelNeg em = true) :
    sumAllPerm 5 (fun p =>
      hiTotalGen (fun i j : Fin 6 => hedge 6 em i.val j.val)
        ⟨0, by omega⟩ (p 0).succ (p 1).succ (p 2).succ (p 3).succ (p 4).succ) < 0 := by
  have hlt : (sumPerm5PN (hiTotalPN (g6OfMask em))).toInt < 0 := PN.isNeg_sound h
  rw [sumPerm5PN_toInt_eq_sumAllPerm] at hlt
  have hcongr : sumAllPerm 5 (fun p => (hiTotalPN (g6OfMask em) (fin5ToV6Succ (p 0)) (fin5ToV6Succ (p 1))
        (fin5ToV6Succ (p 2)) (fin5ToV6Succ (p 3)) (fin5ToV6Succ (p 4))).toInt) =
      sumAllPerm 5 (fun p => hiTotalGen (fun i j : Fin 6 => hedge 6 em i.val j.val)
        ⟨0, Nat.zero_lt_succ 5⟩ (p 0).succ (p 1).succ (p 2).succ (p 3).succ (p 4).succ) := by
    apply sumAllPerm_congr; intro p _
    rw [hiTotalPN_toInt]
    have hsucc : ∀ k : Fin 5, v6ToFin6 (fin5ToV6Succ k) = k.succ := by
      intro k
      have hv5 := fin5_val_cases k
      rcases k with ⟨v, hv⟩; dsimp only at hv5
      rcases hv5 with rfl | rfl | rfl | rfl | rfl <;> rfl
    have hv0 : v6ToFin6 .v0 = ⟨0, Nat.zero_lt_succ 5⟩ := rfl
    have hfun : ∀ a b : V6, (g6OfMask em).ed a b = hedge 6 em (v6ToFin6 a).val (v6ToFin6 b).val :=
      g6OfMask_ed em
    unfold hiTotalGen hiPolSumGen hiBlkSumGen
    simp only [hfun, hsucc, hv0]
  rwa [hcongr] at hlt

end NutzV9.HiEval
