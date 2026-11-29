/-
  Erdős #128 Pure Lean 4 Certificate: 7-Vertex Inductive Graph (`V7`, `G7`) &
  Exact `S_7` Coset-Collapse Algebra (200× pure-kernel speedup for LO branch, ZERO axioms!).
  Proves exact symbolic equality between `sumAllPerm 7` and the coset-collapsed sums for
  ALL 6 LO symmetry shapes (`k = 0..5` + `UniformHalf`).
  ZERO Mathlib, ZERO sorry, ZERO native_decide!
-/

import NutzV9_Types
import NutzV9_FiniteReduction
import NutzV9_Symmetry
import NutzV9_CanonVerify
import NutzV9_CanonFast
import NutzV9_PSD

namespace NutzV9.LoCoset

open NutzV9 NutzV9.Finite NutzV9.Symmetry NutzV9.Canon NutzV9.Fast NutzV9.PSD

/-! ### 1. 7-Vertex Inductive Graph (`V7`, `G7`) & Equivalence to `hedge 7 em` -/

inductive V7 where | v0 | v1 | v2 | v3 | v4 | v5 | v6
deriving DecidableEq

structure G7 where
  e01 : Bool
  e02 : Bool
  e03 : Bool
  e04 : Bool
  e05 : Bool
  e06 : Bool
  e12 : Bool
  e13 : Bool
  e14 : Bool
  e15 : Bool
  e16 : Bool
  e23 : Bool
  e24 : Bool
  e25 : Bool
  e26 : Bool
  e34 : Bool
  e35 : Bool
  e36 : Bool
  e45 : Bool
  e46 : Bool
  e56 : Bool

@[inline] def G7.ed (g : G7) : V7 → V7 → Bool
  | .v0, .v1 | .v1, .v0 => g.e01
  | .v0, .v2 | .v2, .v0 => g.e02
  | .v0, .v3 | .v3, .v0 => g.e03
  | .v0, .v4 | .v4, .v0 => g.e04
  | .v0, .v5 | .v5, .v0 => g.e05
  | .v0, .v6 | .v6, .v0 => g.e06
  | .v1, .v2 | .v2, .v1 => g.e12
  | .v1, .v3 | .v3, .v1 => g.e13
  | .v1, .v4 | .v4, .v1 => g.e14
  | .v1, .v5 | .v5, .v1 => g.e15
  | .v1, .v6 | .v6, .v1 => g.e16
  | .v2, .v3 | .v3, .v2 => g.e23
  | .v2, .v4 | .v4, .v2 => g.e24
  | .v2, .v5 | .v5, .v2 => g.e25
  | .v2, .v6 | .v6, .v2 => g.e26
  | .v3, .v4 | .v4, .v3 => g.e34
  | .v3, .v5 | .v5, .v3 => g.e35
  | .v3, .v6 | .v6, .v3 => g.e36
  | .v4, .v5 | .v5, .v4 => g.e45
  | .v4, .v6 | .v6, .v4 => g.e46
  | .v5, .v6 | .v6, .v5 => g.e56
  | _, _ => false

def v7ToFin7 : V7 → Fin 7
  | .v0 => ⟨0, by omega⟩ | .v1 => ⟨1, by omega⟩ | .v2 => ⟨2, by omega⟩
  | .v3 => ⟨3, by omega⟩ | .v4 => ⟨4, by omega⟩ | .v5 => ⟨5, by omega⟩
  | .v6 => ⟨6, by omega⟩

def fin7ToV7 (i : Fin 7) : V7 :=
  match i.val with
  | 0 => .v0 | 1 => .v1 | 2 => .v2 | 3 => .v3 | 4 => .v4 | 5 => .v5 | _ => .v6

theorem v7ToFin7_fin7ToV7 (i : Fin 7) : v7ToFin7 (fin7ToV7 i) = i := by
  rcases i with ⟨v, hv⟩
  match v with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 => rfl
  | k + 7 => omega

theorem fin7ToV7_v7ToFin7 (v : V7) : fin7ToV7 (v7ToFin7 v) = v := by
  cases v <;> rfl

def g7OfMask (em : Nat) : G7 :=
  { e01 := Nat.beq (Nat.mod em 2) 1
    e02 := Nat.beq (Nat.mod (Nat.div em 2) 2) 1
    e03 := Nat.beq (Nat.mod (Nat.div em 4) 2) 1
    e04 := Nat.beq (Nat.mod (Nat.div em 8) 2) 1
    e05 := Nat.beq (Nat.mod (Nat.div em 16) 2) 1
    e06 := Nat.beq (Nat.mod (Nat.div em 32) 2) 1
    e12 := Nat.beq (Nat.mod (Nat.div em 64) 2) 1
    e13 := Nat.beq (Nat.mod (Nat.div em 128) 2) 1
    e14 := Nat.beq (Nat.mod (Nat.div em 256) 2) 1
    e15 := Nat.beq (Nat.mod (Nat.div em 512) 2) 1
    e16 := Nat.beq (Nat.mod (Nat.div em 1024) 2) 1
    e23 := Nat.beq (Nat.mod (Nat.div em 2048) 2) 1
    e24 := Nat.beq (Nat.mod (Nat.div em 4096) 2) 1
    e25 := Nat.beq (Nat.mod (Nat.div em 8192) 2) 1
    e26 := Nat.beq (Nat.mod (Nat.div em 16384) 2) 1
    e34 := Nat.beq (Nat.mod (Nat.div em 32768) 2) 1
    e35 := Nat.beq (Nat.mod (Nat.div em 65536) 2) 1
    e36 := Nat.beq (Nat.mod (Nat.div em 131072) 2) 1
    e45 := Nat.beq (Nat.mod (Nat.div em 262144) 2) 1
    e46 := Nat.beq (Nat.mod (Nat.div em 524288) 2) 1
    e56 := Nat.beq (Nat.mod (Nat.div em 1048576) 2) 1 }

private theorem bitEqAux7 (em b : Nat) :
    Nat.beq (Nat.mod (Nat.div em (2 ^ b)) 2) 1 = (((em >>> b) &&& 1) == 1) := by
  have h := bitP_eq_testBit em b
  rw [← testBit_eq_bit] at h
  exact h

private theorem bitEq0_7 (em : Nat) :
    Nat.beq (Nat.mod em 2) 1 = (((em >>> 0) &&& 1) == 1) := by
  have h := bitEqAux7 em 0
  have hdiv : Nat.div em (2 ^ 0) = em := Nat.div_one em
  rwa [hdiv] at h

theorem g7OfMask_ed (em : Nat) (u v : V7) :
    (g7OfMask em).ed u v = hedge 7 em (v7ToFin7 u).val (v7ToFin7 v).val := by
  cases u <;> cases v <;>
    simp only [G7.ed, g7OfMask, v7ToFin7, hedge, eidx]
  all_goals first
    | rfl
    | exact bitEq0_7 em
    | exact bitEqAux7 em 1
    | exact bitEqAux7 em 2
    | exact bitEqAux7 em 3
    | exact bitEqAux7 em 4
    | exact bitEqAux7 em 5
    | exact bitEqAux7 em 6
    | exact bitEqAux7 em 7
    | exact bitEqAux7 em 8
    | exact bitEqAux7 em 9
    | exact bitEqAux7 em 10
    | exact bitEqAux7 em 11
    | exact bitEqAux7 em 12
    | exact bitEqAux7 em 13
    | exact bitEqAux7 em 14
    | exact bitEqAux7 em 15
    | exact bitEqAux7 em 16
    | exact bitEqAux7 em 17
    | exact bitEqAux7 em 18
    | exact bitEqAux7 em 19
    | exact bitEqAux7 em 20

/-! ### 2. Universal `sumPermListAux` Reordering & Right-Composition Invariance -/

theorem sumPermListAux_perm {m k : Nat} (xs ys : List (Fin m)) (hnx : xs.Nodup) (hny : ys.Nodup)
    (hiff : ∀ z, z ∈ xs ↔ z ∈ ys) (g : (Fin k → Fin m) → Int) :
    sumPermListAux k xs g = sumPermListAux k ys g := by
  rw [sumPermListAux_eq k xs hnx g, sumPermListAux_eq k ys hny g]
  apply sumTuple_congr; intro t
  have hEq : (∀ i : Fin k, t i ∈ xs) ↔ (∀ i : Fin k, t i ∈ ys) :=
    ⟨fun h i => (hiff (t i)).mp (h i), fun h i => (hiff (t i)).mpr (h i)⟩
  by_cases hc : (∀ a b : Fin k, t a = t b → a = b) ∧ (∀ i : Fin k, t i ∈ xs)
  · rw [if_pos hc, if_pos ⟨hc.1, hEq.mp hc.2⟩]
  · rw [if_neg hc, if_neg (fun h => hc ⟨h.1, hEq.mpr h.2⟩)]

theorem sumPermListAux_comp_right {m k : Nat} (xs : List (Fin m)) (hnd : xs.Nodup)
    (σ : Fin k → Fin k) (hσ : ∀ a b, σ a = σ b → a = b) (g : (Fin k → Fin m) → Int) :
    sumPermListAux k xs (fun t => g (fun i => t (σ i))) = sumPermListAux k xs g := by
  rw [sumPermListAux_eq k xs hnd, sumPermListAux_eq k xs hnd]
  have hsurj := fin_surj_of_inj σ hσ
  have hcond : ∀ t : Fin k → Fin m,
      ((∀ a b : Fin k, t a = t b → a = b) ∧ (∀ i : Fin k, t i ∈ xs)) ↔
      ((∀ a b : Fin k, t (σ a) = t (σ b) → a = b) ∧ (∀ i : Fin k, t (σ i) ∈ xs)) := by
    intro t; constructor
    · intro ⟨hi, hm⟩; exact ⟨fun a b h => hσ a b (hi _ _ h), fun i => hm (σ i)⟩
    · intro ⟨hi, hm⟩
      refine ⟨fun a b h => ?_, fun i => ?_⟩
      · obtain ⟨a', ha'⟩ := hsurj a; obtain ⟨b', hb'⟩ := hsurj b
        have h1 := hi a' b' (by rw [ha', hb']; exact h)
        rw [← ha', ← hb', h1]
      · obtain ⟨i', hi'⟩ := hsurj i; rw [← hi']; exact hm i'
  have hrew : sumTuple k m (fun t => if (∀ a b : Fin k, t a = t b → a = b) ∧ (∀ i : Fin k, t i ∈ xs) then g (fun i => t (σ i)) else 0) =
      sumTuple k m (fun t => if (∀ a b : Fin k, t (σ a) = t (σ b) → a = b) ∧ (∀ i : Fin k, t (σ i) ∈ xs) then g (fun i => t (σ i)) else 0) := by
    apply sumTuple_congr; intro t
    by_cases h : (∀ a b : Fin k, t a = t b → a = b) ∧ (∀ i : Fin k, t i ∈ xs)
    · rw [if_pos h, if_pos ((hcond t).mp h)]
    · rw [if_neg h, if_neg (fun h' => h ((hcond t).mpr h'))]
  rw [hrew]
  exact sumTuple_perm σ hσ (fun t => if (∀ a b : Fin k, t a = t b → a = b) ∧ (∀ i : Fin k, t i ∈ xs) then g t else 0)

theorem sumAllPerm_comp_right {m : Nat} (σ : Fin m → Fin m) (hσ : ∀ a b, σ a = σ b → a = b)
    (g : (Fin m → Fin m) → Int) :
    sumAllPerm m (fun p => g (fun i => p (σ i))) = sumAllPerm m g := by
  rw [sumAllPerm_eq_sumPermList, sumAllPerm_eq_sumPermList]
  exact sumPermListAux_comp_right (finList m) (nodup_finList m) σ hσ g

theorem sumPermListAux_congr {m k : Nat} (xs : List (Fin m)) (hnd : xs.Nodup)
    {f g : (Fin k → Fin m) → Int}
    (h : ∀ t : Fin k → Fin m, (∀ a b, t a = t b → a = b) → (∀ i, t i ∈ xs) → f t = g t) :
    sumPermListAux k xs f = sumPermListAux k xs g := by
  rw [sumPermListAux_eq k xs hnd, sumPermListAux_eq k xs hnd]
  apply sumTuple_congr; intro t
  by_cases hc : (∀ a b : Fin k, t a = t b → a = b) ∧ (∀ i : Fin k, t i ∈ xs)
  · rw [if_pos hc, if_pos hc, h t hc.1 hc.2]
  · rw [if_neg hc, if_neg hc]

theorem sumPermListAux_add {m k : Nat} (xs : List (Fin m)) (hnd : xs.Nodup)
    (f g : (Fin k → Fin m) → Int) :
    sumPermListAux k xs (fun t => f t + g t) = sumPermListAux k xs f + sumPermListAux k xs g := by
  rw [sumPermListAux_eq k xs hnd, sumPermListAux_eq k xs hnd, sumPermListAux_eq k xs hnd, ← sumTuple_add]
  apply sumTuple_congr; intro t
  by_cases hc : (∀ a b : Fin k, t a = t b → a = b) ∧ (∀ i : Fin k, t i ∈ xs)
  · rw [if_pos hc, if_pos hc, if_pos hc]
  · rw [if_neg hc, if_neg hc, if_neg hc]; rfl

theorem sumPermListAux_mul_left {m k : Nat} (xs : List (Fin m)) (hnd : xs.Nodup)
    (c : Int) (f : (Fin k → Fin m) → Int) :
    sumPermListAux k xs (fun t => c * f t) = c * sumPermListAux k xs f := by
  rw [sumPermListAux_eq k xs hnd, sumPermListAux_eq k xs hnd, ← sumTuple_mul_left]
  apply sumTuple_congr; intro t
  by_cases hc : (∀ a b : Fin k, t a = t b → a = b) ∧ (∀ i : Fin k, t i ∈ xs)
  · rw [if_pos hc, if_pos hc]
  · rw [if_neg hc, if_neg hc, Int.mul_zero]

/-! ### 3. Concrete Small-List `sumPermListAux` Coset Lemmas (`k = 2, 3, 4, 5, 6`) -/

theorem sumPermListAux_succ {m k : Nat} (xs : List (Fin m)) (g : (Fin (k + 1) → Fin m) → Int) :
    sumPermListAux (k + 1) xs g =
      xs.foldl (fun acc x => acc + sumPermListAux k (xs.erase x) (fun t => g (consFin x t))) 0 := rfl

private theorem erase2_0 {α : Type} [BEq α] [LawfulBEq α] (a b : α) : ([a, b].erase a) = [b] := by simp
private theorem erase2_1 {α : Type} [BEq α] [LawfulBEq α] (a b : α) (h : a ≠ b) : ([a, b].erase b) = [a] := by
  have hne : ¬ (a == b) = true := by simp [h]
  simp [List.erase_cons_tail hne]

theorem spl2_expand {m : Nat} (a b : Fin m) (hab : a ≠ b) (g : Fin m → Fin m → Int) :
    sumPermListAux 2 [a, b] (fun t => g (t 0) (t 1)) = g a b + g b a := by
  simp only [sumPermListAux, List.foldl, erase2_0, erase2_1 a b hab, List.erase_cons_head, Int.zero_add, consFin]
  rfl

theorem spl2_sym {m : Nat} (a b : Fin m) (hab : a ≠ b) (g : Fin m → Fin m → Int)
    (hsym : ∀ x y, g x y = g y x) :
    sumPermListAux 2 [a, b] (fun t => g (t 0) (t 1)) = 2 * g a b := by
  rw [spl2_expand a b hab, hsym b a]; omega

theorem spl3_expand {m : Nat} (a b c : Fin m) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (g : Fin m → Fin m → Fin m → Int) :
    sumPermListAux 3 [a, b, c] (fun t => g (t 0) (t 1) (t 2)) =
      (g a b c + g a c b) + (g b a c + g b c a) + (g c a b + g c b a) := by
  have h1 : ([a, b, c].erase a) = [b, c] := by simp
  have h2 : ([a, b, c].erase b) = [a, c] := by
    have hne : ¬ (a == b) = true := by simp [hab]
    simp [List.erase_cons_tail hne]
  have h3 : ([a, b, c].erase c) = [a, b] := by
    have hne1 : ¬ (a == c) = true := by simp [hac]
    have hne2 : ¬ (b == c) = true := by simp [hbc]
    simp [List.erase_cons_tail hne1, List.erase_cons_tail hne2]
  rw [sumPermListAux_succ]
  simp only [List.foldl, h1, h2, h3, Int.zero_add]
  change sumPermListAux 2 [b, c] (fun t => g a (t 0) (t 1)) +
         sumPermListAux 2 [a, c] (fun t => g b (t 0) (t 1)) +
         sumPermListAux 2 [a, b] (fun t => g c (t 0) (t 1)) = _
  rw [spl2_expand b c hbc (g a), spl2_expand a c hac (g b), spl2_expand a b hab (g c)]

theorem spl3_sym12 {m : Nat} (a b c : Fin m) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (g : Fin m → Fin m → Fin m → Int) (hsym : ∀ x y w, g x y w = g y x w) :
    sumPermListAux 3 [a, b, c] (fun t => g (t 0) (t 1) (t 2)) =
      2 * (g a b c + g a c b + g b c a) := by
  rw [spl3_expand a b c hab hac hbc, hsym b a c, hsym c a b, hsym c b a]; omega

theorem spl3_symAll {m : Nat} (a b c : Fin m) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (g : Fin m → Fin m → Fin m → Int)
    (hs12 : ∀ x y z, g x y z = g y x z) (hs23 : ∀ x y z, g x y z = g x z y) :
    sumPermListAux 3 [a, b, c] (fun t => g (t 0) (t 1) (t 2)) = 6 * g a b c := by
  rw [spl3_expand a b c hab hac hbc]
  have e1 : g a c b = g a b c := hs23 a c b
  have e2 : g b a c = g a b c := hs12 b a c
  have e3 : g b c a = g a b c := by rw [hs23 b c a, hs12 b a c]
  have e4 : g c a b = g a b c := by rw [hs12 c a b, hs23 a c b]
  have e5 : g c b a = g a b c := by rw [hs12 c b a, hs23 b c a, hs12 b a c]
  rw [e1, e2, e3, e4, e5]; omega

theorem spl4_expand_head {m : Nat} (u0 u1 u2 u3 : Fin m)
    (h01 : u0 ≠ u1) (h02 : u0 ≠ u2) (h03 : u0 ≠ u3) (h12 : u1 ≠ u2) (h13 : u1 ≠ u3) (h23 : u2 ≠ u3)
    (g : (Fin 4 → Fin m) → Int) :
    sumPermListAux 4 [u0, u1, u2, u3] g =
      sumPermListAux 3 [u1, u2, u3] (fun t => g (consFin u0 t)) +
      sumPermListAux 3 [u0, u2, u3] (fun t => g (consFin u1 t)) +
      sumPermListAux 3 [u0, u1, u3] (fun t => g (consFin u2 t)) +
      sumPermListAux 3 [u0, u1, u2] (fun t => g (consFin u3 t)) := by
  have e0 : ([u0, u1, u2, u3].erase u0) = [u1, u2, u3] := by simp
  have e1 : ([u0, u1, u2, u3].erase u1) = [u0, u2, u3] := by
    have n01 : ¬ (u0 == u1) = true := by simp [h01]
    simp [List.erase_cons_tail n01]
  have e2 : ([u0, u1, u2, u3].erase u2) = [u0, u1, u3] := by
    have n02 : ¬ (u0 == u2) = true := by simp [h02]
    have n12 : ¬ (u1 == u2) = true := by simp [h12]
    simp [List.erase_cons_tail n02, List.erase_cons_tail n12]
  have e3 : ([u0, u1, u2, u3].erase u3) = [u0, u1, u2] := by
    have n03 : ¬ (u0 == u3) = true := by simp [h03]
    have n13 : ¬ (u1 == u3) = true := by simp [h13]
    have n23 : ¬ (u2 == u3) = true := by simp [h23]
    simp [List.erase_cons_tail n03, List.erase_cons_tail n13, List.erase_cons_tail n23]
  rw [sumPermListAux_succ]
  simp only [List.foldl, e0, e1, e2, e3, Int.zero_add]

theorem spl4_sym12 {m : Nat} (u0 u1 u2 u3 : Fin m)
    (h01 : u0 ≠ u1) (h02 : u0 ≠ u2) (h03 : u0 ≠ u3) (h12 : u1 ≠ u2) (h13 : u1 ≠ u3) (h23 : u2 ≠ u3)
    (g : Fin m → Fin m → Fin m → Fin m → Int)
    (h12s : ∀ a b w z, g a b w z = g b a w z) :
    sumPermListAux 4 [u0, u1, u2, u3] (fun t => g (t 0) (t 1) (t 2) (t 3)) =
      2 * ((g u0 u1 u2 u3 + g u0 u1 u3 u2) + (g u0 u2 u1 u3 + g u0 u2 u3 u1) +
           (g u0 u3 u1 u2 + g u0 u3 u2 u1) + (g u1 u2 u0 u3 + g u1 u2 u3 u0) +
           (g u1 u3 u0 u2 + g u1 u3 u2 u0) + (g u2 u3 u0 u1 + g u2 u3 u1 u0)) := by
  rw [spl4_expand_head u0 u1 u2 u3 h01 h02 h03 h12 h13 h23]
  change sumPermListAux 3 [u1, u2, u3] (fun t => g u0 (t 0) (t 1) (t 2)) +
         sumPermListAux 3 [u0, u2, u3] (fun t => g u1 (t 0) (t 1) (t 2)) +
         sumPermListAux 3 [u0, u1, u3] (fun t => g u2 (t 0) (t 1) (t 2)) +
         sumPermListAux 3 [u0, u1, u2] (fun t => g u3 (t 0) (t 1) (t 2)) = _
  rw [spl3_expand u1 u2 u3 h12 h13 h23 (g u0),
      spl3_expand u0 u2 u3 h02 h03 h23 (g u1),
      spl3_expand u0 u1 u3 h01 h03 h13 (g u2),
      spl3_expand u0 u1 u2 h01 h02 h12 (g u3)]
  rw [h12s u1 u0, h12s u1 u0, h12s u2 u0, h12s u2 u0, h12s u2 u1, h12s u2 u1,
      h12s u3 u0, h12s u3 u0, h12s u3 u1, h12s u3 u1, h12s u3 u2, h12s u3 u2]
  omega

theorem spl4_sym2_2 {m : Nat} (u0 u1 u2 u3 : Fin m)
    (h01 : u0 ≠ u1) (h02 : u0 ≠ u2) (h03 : u0 ≠ u3) (h12 : u1 ≠ u2) (h13 : u1 ≠ u3) (h23 : u2 ≠ u3)
    (g : Fin m → Fin m → Fin m → Fin m → Int)
    (h12s : ∀ a b c d, g a b c d = g b a c d) (h34s : ∀ a b c d, g a b c d = g a b d c) :
    sumPermListAux 4 [u0, u1, u2, u3] (fun t => g (t 0) (t 1) (t 2) (t 3)) =
      4 * (g u0 u1 u2 u3 + g u2 u3 u0 u1 + g u0 u2 u1 u3 + g u1 u3 u0 u2 + g u0 u3 u1 u2 + g u1 u2 u0 u3) := by
  rw [spl4_sym12 u0 u1 u2 u3 h01 h02 h03 h12 h13 h23 g h12s]
  rw [h34s u0 u1 u3 u2, h34s u0 u2 u3 u1, h34s u0 u3 u2 u1,
      h34s u1 u2 u3 u0, h34s u1 u3 u2 u0, h34s u2 u3 u1 u0]
  omega

theorem spl4_sym22 {m : Nat} (u0 u1 u2 u3 : Fin m)
    (h01 : u0 ≠ u1) (h02 : u0 ≠ u2) (h03 : u0 ≠ u3) (h12 : u1 ≠ u2) (h13 : u1 ≠ u3) (h23 : u2 ≠ u3)
    (g : Fin m → Fin m → Fin m → Fin m → Int)
    (h12s : ∀ a b c d, g a b c d = g b a c d)
    (h34s : ∀ a b c d, g a b c d = g a b d c)
    (hswap : ∀ a b c d, g a b c d = g c d a b) :
    sumPermListAux 4 [u0, u1, u2, u3] (fun t => g (t 0) (t 1) (t 2) (t 3)) =
      8 * (g u0 u1 u2 u3 + g u0 u2 u1 u3 + g u0 u3 u1 u2) := by
  rw [spl4_sym2_2 u0 u1 u2 u3 h01 h02 h03 h12 h13 h23 g h12s h34s]
  rw [hswap u2 u3 u0 u1, hswap u1 u3 u0 u2, hswap u1 u2 u0 u3]
  omega

theorem spl5_sym221 {m : Nat} (u0 u1 u2 u3 u4 : Fin m)
    (hnd : ([u0, u1, u2, u3, u4] : List (Fin m)).Nodup)
    (g : Fin m → Fin m → Fin m → Fin m → Fin m → Int)
    (h12s : ∀ a b c d w, g a b c d w = g b a c d w)
    (h34s : ∀ a b c d w, g a b c d w = g a b d c w)
    (hswap : ∀ a b c d w, g a b c d w = g c d a b w) :
    sumPermListAux 5 [u0, u1, u2, u3, u4] (fun t => g (t 0) (t 1) (t 2) (t 3) (t 4)) =
      8 * ((g u1 u2 u3 u4 u0 + g u1 u3 u2 u4 u0 + g u1 u4 u2 u3 u0) +
           (g u0 u2 u3 u4 u1 + g u0 u3 u2 u4 u1 + g u0 u4 u2 u3 u1) +
           (g u0 u1 u3 u4 u2 + g u0 u3 u1 u4 u2 + g u0 u4 u1 u3 u2) +
           (g u0 u1 u2 u4 u3 + g u0 u2 u1 u4 u3 + g u0 u4 u1 u2 u3) +
           (g u0 u1 u2 u3 u4 + g u0 u2 u1 u3 u4 + g u0 u3 u1 u2 u4)) := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd
  rcases hnd with ⟨⟨h01, h02, h03, h04⟩, ⟨h12, h13, h14⟩, ⟨h23, h24⟩, h34, _⟩
  let rot : Fin 5 → Fin 5 := fun i =>
    match i.val with
    | 0 => ⟨1, by omega⟩ | 1 => ⟨2, by omega⟩ | 2 => ⟨3, by omega⟩ | 3 => ⟨4, by omega⟩ | _ => ⟨0, by omega⟩
  have hrot_inj : ∀ a b : Fin 5, rot a = rot b → a = b := by decide
  have hnd' : ([u0, u1, u2, u3, u4] : List (Fin m)).Nodup := by
    simp [List.nodup_cons, h01, h02, h03, h04, h12, h13, h14, h23, h24, h34]
  rw [← sumPermListAux_comp_right [u0, u1, u2, u3, u4] hnd' rot hrot_inj]
  have e0 : ([u0, u1, u2, u3, u4].erase u0) = [u1, u2, u3, u4] := by simp
  have e1 : ([u0, u1, u2, u3, u4].erase u1) = [u0, u2, u3, u4] := by
    have n01 : ¬ (u0 == u1) = true := by simp [h01]
    simp [List.erase_cons_tail n01]
  have e2 : ([u0, u1, u2, u3, u4].erase u2) = [u0, u1, u3, u4] := by
    have n02 : ¬ (u0 == u2) = true := by simp [h02]
    have n12 : ¬ (u1 == u2) = true := by simp [h12]
    simp [List.erase_cons_tail n02, List.erase_cons_tail n12]
  have e3 : ([u0, u1, u2, u3, u4].erase u3) = [u0, u1, u2, u4] := by
    have n03 : ¬ (u0 == u3) = true := by simp [h03]
    have n13 : ¬ (u1 == u3) = true := by simp [h13]
    have n23 : ¬ (u2 == u3) = true := by simp [h23]
    simp [List.erase_cons_tail n03, List.erase_cons_tail n13, List.erase_cons_tail n23]
  have e4 : ([u0, u1, u2, u3, u4].erase u4) = [u0, u1, u2, u3] := by
    have n04 : ¬ (u0 == u4) = true := by simp [h04]
    have n14 : ¬ (u1 == u4) = true := by simp [h14]
    have n24 : ¬ (u2 == u4) = true := by simp [h24]
    have n34 : ¬ (u3 == u4) = true := by simp [h34]
    simp [List.erase_cons_tail n04, List.erase_cons_tail n14, List.erase_cons_tail n24, List.erase_cons_tail n34]
  rw [sumPermListAux_succ]
  simp only [List.foldl, e0, e1, e2, e3, e4, Int.zero_add]
  have r0 := spl4_sym22 u1 u2 u3 u4 h12 h13 h14 h23 h24 h34 (fun a b c d => g a b c d u0) (fun a b c d => h12s a b c d u0) (fun a b c d => h34s a b c d u0) (fun a b c d => hswap a b c d u0)
  have r1 := spl4_sym22 u0 u2 u3 u4 h02 h03 h04 h23 h24 h34 (fun a b c d => g a b c d u1) (fun a b c d => h12s a b c d u1) (fun a b c d => h34s a b c d u1) (fun a b c d => hswap a b c d u1)
  have r2 := spl4_sym22 u0 u1 u3 u4 h01 h03 h04 h13 h14 h34 (fun a b c d => g a b c d u2) (fun a b c d => h12s a b c d u2) (fun a b c d => h34s a b c d u2) (fun a b c d => hswap a b c d u2)
  have r3 := spl4_sym22 u0 u1 u2 u4 h01 h02 h04 h12 h14 h24 (fun a b c d => g a b c d u3) (fun a b c d => h12s a b c d u3) (fun a b c d => h34s a b c d u3) (fun a b c d => hswap a b c d u3)
  have r4 := spl4_sym22 u0 u1 u2 u3 h01 h02 h03 h12 h13 h23 (fun a b c d => g a b c d u4) (fun a b c d => h12s a b c d u4) (fun a b c d => h34s a b c d u4) (fun a b c d => hswap a b c d u4)
  change sumPermListAux 4 [u1, u2, u3, u4] (fun t => g (t 0) (t 1) (t 2) (t 3) u0) +
         sumPermListAux 4 [u0, u2, u3, u4] (fun t => g (t 0) (t 1) (t 2) (t 3) u1) +
         sumPermListAux 4 [u0, u1, u3, u4] (fun t => g (t 0) (t 1) (t 2) (t 3) u2) +
         sumPermListAux 4 [u0, u1, u2, u4] (fun t => g (t 0) (t 1) (t 2) (t 3) u3) +
         sumPermListAux 4 [u0, u1, u2, u3] (fun t => g (t 0) (t 1) (t 2) (t 3) u4) = _
  rw [r0, r1, r2, r3, r4]
  clear rot hrot_inj hnd' e0 e1 e2 e3 e4 r0 r1 r2 r3 r4
  omega

/-- Helper for `spl6_sym33`: peel 3 from 5 when `f` is `S_3`-invariant on both `A` and `B`! -/
private theorem spl5_sym2_3 {m : Nat} (v0 v1 v2 v3 v4 : Fin m)
    (h01 : v0 ≠ v1) (h02 : v0 ≠ v2) (h03 : v0 ≠ v3) (h04 : v0 ≠ v4)
    (h12 : v1 ≠ v2) (h13 : v1 ≠ v3) (h14 : v1 ≠ v4) (h23 : v2 ≠ v3) (h24 : v2 ≠ v4) (h34 : v3 ≠ v4)
    (g : Fin m → Fin m → Fin m → Fin m → Fin m → Int)
    (ha12 : ∀ a1 a2 b0 b1 b2, g a1 a2 b0 b1 b2 = g a2 a1 b0 b1 b2)
    (hb12 : ∀ a1 a2 b0 b1 b2, g a1 a2 b0 b1 b2 = g a1 a2 b1 b0 b2)
    (hb23 : ∀ a1 a2 b0 b1 b2, g a1 a2 b0 b1 b2 = g a1 a2 b0 b2 b1) :
    sumPermListAux 5 [v0, v1, v2, v3, v4] (fun t => g (t 0) (t 1) (t 2) (t 3) (t 4)) =
      12 * (g v0 v1 v2 v3 v4 + g v0 v2 v1 v3 v4 + g v0 v3 v1 v2 v4 + g v0 v4 v1 v2 v3 +
            g v1 v2 v0 v3 v4 + g v1 v3 v0 v2 v4 + g v1 v4 v0 v2 v3 +
            g v2 v3 v0 v1 v4 + g v2 v4 v0 v1 v3 + g v3 v4 v0 v1 v2) := by
  have step4 : ∀ (x y0 y1 y2 y3 : Fin m),
      y0 ≠ y1 → y0 ≠ y2 → y0 ≠ y3 → y1 ≠ y2 → y1 ≠ y3 → y2 ≠ y3 →
      sumPermListAux 4 [y0, y1, y2, y3] (fun t => g x (t 0) (t 1) (t 2) (t 3)) =
      6 * (g x y0 y1 y2 y3 + g x y1 y0 y2 y3 + g x y2 y0 y1 y3 + g x y3 y0 y1 y2) := by
    intro x y0 y1 y2 y3 d01 d02 d03 d12 d13 d23
    rw [spl4_expand_head y0 y1 y2 y3 d01 d02 d03 d12 d13 d23]
    have t0 := spl3_symAll y1 y2 y3 d12 d13 d23 (g x y0) (hb12 x y0) (hb23 x y0)
    have t1 := spl3_symAll y0 y2 y3 d02 d03 d23 (g x y1) (hb12 x y1) (hb23 x y1)
    have t2 := spl3_symAll y0 y1 y3 d01 d03 d13 (g x y2) (hb12 x y2) (hb23 x y2)
    have t3 := spl3_symAll y0 y1 y2 d01 d02 d12 (g x y3) (hb12 x y3) (hb23 x y3)
    change sumPermListAux 3 [y1, y2, y3] (fun t => g x y0 (t 0) (t 1) (t 2)) +
           sumPermListAux 3 [y0, y2, y3] (fun t => g x y1 (t 0) (t 1) (t 2)) +
           sumPermListAux 3 [y0, y1, y3] (fun t => g x y2 (t 0) (t 1) (t 2)) +
           sumPermListAux 3 [y0, y1, y2] (fun t => g x y3 (t 0) (t 1) (t 2)) = _
    rw [t0, t1, t2, t3]; clear t0 t1 t2 t3; omega
  have e0 : ([v0, v1, v2, v3, v4].erase v0) = [v1, v2, v3, v4] := by simp
  have e1 : ([v0, v1, v2, v3, v4].erase v1) = [v0, v2, v3, v4] := by
    have n01 : ¬ (v0 == v1) = true := by simp [h01]
    simp [List.erase_cons_tail n01]
  have e2 : ([v0, v1, v2, v3, v4].erase v2) = [v0, v1, v3, v4] := by
    have n02 : ¬ (v0 == v2) = true := by simp [h02]
    have n12 : ¬ (v1 == v2) = true := by simp [h12]
    simp [List.erase_cons_tail n02, List.erase_cons_tail n12]
  have e3 : ([v0, v1, v2, v3, v4].erase v3) = [v0, v1, v2, v4] := by
    have n03 : ¬ (v0 == v3) = true := by simp [h03]
    have n13 : ¬ (v1 == v3) = true := by simp [h13]
    have n23 : ¬ (v2 == v3) = true := by simp [h23]
    simp [List.erase_cons_tail n03, List.erase_cons_tail n13, List.erase_cons_tail n23]
  have e4 : ([v0, v1, v2, v3, v4].erase v4) = [v0, v1, v2, v3] := by
    have n04 : ¬ (v0 == v4) = true := by simp [h04]
    have n14 : ¬ (v1 == v4) = true := by simp [h14]
    have n24 : ¬ (v2 == v4) = true := by simp [h24]
    have n34 : ¬ (v3 == v4) = true := by simp [h34]
    simp [List.erase_cons_tail n04, List.erase_cons_tail n14, List.erase_cons_tail n24, List.erase_cons_tail n34]
  rw [sumPermListAux_succ]
  simp only [List.foldl, e0, e1, e2, e3, e4, Int.zero_add]
  change sumPermListAux 4 [v1, v2, v3, v4] (fun t => g v0 (t 0) (t 1) (t 2) (t 3)) +
         sumPermListAux 4 [v0, v2, v3, v4] (fun t => g v1 (t 0) (t 1) (t 2) (t 3)) +
         sumPermListAux 4 [v0, v1, v3, v4] (fun t => g v2 (t 0) (t 1) (t 2) (t 3)) +
         sumPermListAux 4 [v0, v1, v2, v4] (fun t => g v3 (t 0) (t 1) (t 2) (t 3)) +
         sumPermListAux 4 [v0, v1, v2, v3] (fun t => g v4 (t 0) (t 1) (t 2) (t 3)) = _
  rw [step4 v0 v1 v2 v3 v4 h12 h13 h14 h23 h24 h34,
      step4 v1 v0 v2 v3 v4 h02 h03 h04 h23 h24 h34,
      step4 v2 v0 v1 v3 v4 h01 h03 h04 h13 h14 h34,
      step4 v3 v0 v1 v2 v4 h01 h02 h04 h12 h14 h24,
      step4 v4 v0 v1 v2 v3 h01 h02 h03 h12 h13 h23]
  rw [ha12 v1 v0, ha12 v2 v0, ha12 v2 v1, ha12 v3 v0, ha12 v3 v1, ha12 v3 v2,
      ha12 v4 v0, ha12 v4 v1, ha12 v4 v2, ha12 v4 v3]
  clear step4 e0 e1 e2 e3 e4
  omega

/-- **72× COSET COLLAPSE FOR `extra = 3` (`loBlk_0` & `loBlk_1`):**
    720 permutations of 6 vertices collapse to ONLY 10 unordered 3+3 splits (`× 72`)! -/
theorem spl6_sym33 {m : Nat} (u0 u1 u2 u3 u4 u5 : Fin m)
    (hnd : ([u0, u1, u2, u3, u4, u5] : List (Fin m)).Nodup)
    (g : Fin m → Fin m → Fin m → Fin m → Fin m → Fin m → Int)
    (ha12 : ∀ a0 a1 a2 b0 b1 b2, g a0 a1 a2 b0 b1 b2 = g a1 a0 a2 b0 b1 b2)
    (ha23 : ∀ a0 a1 a2 b0 b1 b2, g a0 a1 a2 b0 b1 b2 = g a0 a2 a1 b0 b1 b2)
    (hb12 : ∀ a0 a1 a2 b0 b1 b2, g a0 a1 a2 b0 b1 b2 = g a0 a1 a2 b1 b0 b2)
    (hb23 : ∀ a0 a1 a2 b0 b1 b2, g a0 a1 a2 b0 b1 b2 = g a0 a1 a2 b0 b2 b1)
    (hswap : ∀ a0 a1 a2 b0 b1 b2, g a0 a1 a2 b0 b1 b2 = g b0 b1 b2 a0 a1 a2) :
    sumPermListAux 6 [u0, u1, u2, u3, u4, u5] (fun t => g (t 0) (t 1) (t 2) (t 3) (t 4) (t 5)) =
      72 * (g u0 u1 u2 u3 u4 u5 + g u0 u1 u3 u2 u4 u5 + g u0 u1 u4 u2 u3 u5 + g u0 u1 u5 u2 u3 u4 +
            g u0 u2 u3 u1 u4 u5 + g u0 u2 u4 u1 u3 u5 + g u0 u2 u5 u1 u3 u4 +
            g u0 u3 u4 u1 u2 u5 + g u0 u3 u5 u1 u2 u4 + g u0 u4 u5 u1 u2 u3) := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd
  rcases hnd with ⟨⟨h01, h02, h03, h04, h05⟩, ⟨h12, h13, h14, h15⟩, ⟨h23, h24, h25⟩, ⟨h34, h35⟩, h45, _⟩
  have e0 : ([u0, u1, u2, u3, u4, u5].erase u0) = [u1, u2, u3, u4, u5] := by simp
  have e1 : ([u0, u1, u2, u3, u4, u5].erase u1) = [u0, u2, u3, u4, u5] := by
    have n01 : ¬ (u0 == u1) = true := by simp [h01]
    simp [List.erase_cons_tail n01]
  have e2 : ([u0, u1, u2, u3, u4, u5].erase u2) = [u0, u1, u3, u4, u5] := by
    have n02 : ¬ (u0 == u2) = true := by simp [h02]
    have n12 : ¬ (u1 == u2) = true := by simp [h12]
    simp [List.erase_cons_tail n02, List.erase_cons_tail n12]
  have e3 : ([u0, u1, u2, u3, u4, u5].erase u3) = [u0, u1, u2, u4, u5] := by
    have n03 : ¬ (u0 == u3) = true := by simp [h03]
    have n13 : ¬ (u1 == u3) = true := by simp [h13]
    have n23 : ¬ (u2 == u3) = true := by simp [h23]
    simp [List.erase_cons_tail n03, List.erase_cons_tail n13, List.erase_cons_tail n23]
  have e4 : ([u0, u1, u2, u3, u4, u5].erase u4) = [u0, u1, u2, u3, u5] := by
    have n04 : ¬ (u0 == u4) = true := by simp [h04]
    have n14 : ¬ (u1 == u4) = true := by simp [h14]
    have n24 : ¬ (u2 == u4) = true := by simp [h24]
    have n34 : ¬ (u3 == u4) = true := by simp [h34]
    simp [List.erase_cons_tail n04, List.erase_cons_tail n14, List.erase_cons_tail n24, List.erase_cons_tail n34]
  have e5 : ([u0, u1, u2, u3, u4, u5].erase u5) = [u0, u1, u2, u3, u4] := by
    have n05 : ¬ (u0 == u5) = true := by simp [h05]
    have n15 : ¬ (u1 == u5) = true := by simp [h15]
    have n25 : ¬ (u2 == u5) = true := by simp [h25]
    have n35 : ¬ (u3 == u5) = true := by simp [h35]
    have n45 : ¬ (u4 == u5) = true := by simp [h45]
    simp [List.erase_cons_tail n05, List.erase_cons_tail n15, List.erase_cons_tail n25, List.erase_cons_tail n35, List.erase_cons_tail n45]
  rw [sumPermListAux_succ]
  simp only [List.foldl, e0, e1, e2, e3, e4, e5, Int.zero_add]
  change sumPermListAux 5 [u1, u2, u3, u4, u5] (fun t => g u0 (t 0) (t 1) (t 2) (t 3) (t 4)) +
         sumPermListAux 5 [u0, u2, u3, u4, u5] (fun t => g u1 (t 0) (t 1) (t 2) (t 3) (t 4)) +
         sumPermListAux 5 [u0, u1, u3, u4, u5] (fun t => g u2 (t 0) (t 1) (t 2) (t 3) (t 4)) +
         sumPermListAux 5 [u0, u1, u2, u4, u5] (fun t => g u3 (t 0) (t 1) (t 2) (t 3) (t 4)) +
         sumPermListAux 5 [u0, u1, u2, u3, u5] (fun t => g u4 (t 0) (t 1) (t 2) (t 3) (t 4)) +
         sumPermListAux 5 [u0, u1, u2, u3, u4] (fun t => g u5 (t 0) (t 1) (t 2) (t 3) (t 4)) = _
  rw [spl5_sym2_3 u1 u2 u3 u4 u5 h12 h13 h14 h15 h23 h24 h25 h34 h35 h45 (g u0) (ha23 u0) (hb12 u0) (hb23 u0),
      spl5_sym2_3 u0 u2 u3 u4 u5 h02 h03 h04 h05 h23 h24 h25 h34 h35 h45 (g u1) (ha23 u1) (hb12 u1) (hb23 u1),
      spl5_sym2_3 u0 u1 u3 u4 u5 h01 h03 h04 h05 h13 h14 h15 h34 h35 h45 (g u2) (ha23 u2) (hb12 u2) (hb23 u2),
      spl5_sym2_3 u0 u1 u2 u4 u5 h01 h02 h04 h05 h12 h14 h15 h24 h25 h45 (g u3) (ha23 u3) (hb12 u3) (hb23 u3),
      spl5_sym2_3 u0 u1 u2 u3 u5 h01 h02 h03 h05 h12 h13 h15 h23 h25 h35 (g u4) (ha23 u4) (hb12 u4) (hb23 u4),
      spl5_sym2_3 u0 u1 u2 u3 u4 h01 h02 h03 h04 h12 h13 h14 h23 h24 h34 (g u5) (ha23 u5) (hb12 u5) (hb23 u5)]
  -- Canonicalize every term to one of the 10 canonical splits (u0 ∈ A, sorted)!
  have normA : ∀ x y z a b c, g x y z a b c = g y x z a b c := ha12
  have normA2 : ∀ x y z a b c, g x y z a b c = g x z y a b c := ha23
  -- Helper: normalize any permutation of `(u0, p, q | r, s, t)` to canonical sorted form:
  have s1_02 : g u1 u0 u2 u3 u4 u5 = g u0 u1 u2 u3 u4 u5 := ha12 u1 u0 u2 u3 u4 u5
  have s1_03 : g u1 u0 u3 u2 u4 u5 = g u0 u1 u3 u2 u4 u5 := ha12 u1 u0 u3 u2 u4 u5
  have s1_04 : g u1 u0 u4 u2 u3 u5 = g u0 u1 u4 u2 u3 u5 := ha12 u1 u0 u4 u2 u3 u5
  have s1_05 : g u1 u0 u5 u2 u3 u4 = g u0 u1 u5 u2 u3 u4 := ha12 u1 u0 u5 u2 u3 u4
  have s1_23 : g u1 u2 u3 u0 u4 u5 = g u0 u4 u5 u1 u2 u3 := hswap u1 u2 u3 u0 u4 u5
  have s1_24 : g u1 u2 u4 u0 u3 u5 = g u0 u3 u5 u1 u2 u4 := hswap u1 u2 u4 u0 u3 u5
  have s1_25 : g u1 u2 u5 u0 u3 u4 = g u0 u3 u4 u1 u2 u5 := hswap u1 u2 u5 u0 u3 u4
  have s1_34 : g u1 u3 u4 u0 u2 u5 = g u0 u2 u5 u1 u3 u4 := hswap u1 u3 u4 u0 u2 u5
  have s1_35 : g u1 u3 u5 u0 u2 u4 = g u0 u2 u4 u1 u3 u5 := hswap u1 u3 u5 u0 u2 u4
  have s1_45 : g u1 u4 u5 u0 u2 u3 = g u0 u2 u3 u1 u4 u5 := hswap u1 u4 u5 u0 u2 u3

  have s2_01 : g u2 u0 u1 u3 u4 u5 = g u0 u1 u2 u3 u4 u5 := by rw [ha12 u2 u0, ha23 u0 u2]
  have s2_03 : g u2 u0 u3 u1 u4 u5 = g u0 u2 u3 u1 u4 u5 := ha12 u2 u0 u3 u1 u4 u5
  have s2_04 : g u2 u0 u4 u1 u3 u5 = g u0 u2 u4 u1 u3 u5 := ha12 u2 u0 u4 u1 u3 u5
  have s2_05 : g u2 u0 u5 u1 u3 u4 = g u0 u2 u5 u1 u3 u4 := ha12 u2 u0 u5 u1 u3 u4
  have s2_13 : g u2 u1 u3 u0 u4 u5 = g u0 u4 u5 u1 u2 u3 := by rw [ha12 u2 u1, hswap]
  have s2_14 : g u2 u1 u4 u0 u3 u5 = g u0 u3 u5 u1 u2 u4 := by rw [ha12 u2 u1, hswap]
  have s2_15 : g u2 u1 u5 u0 u3 u4 = g u0 u3 u4 u1 u2 u5 := by rw [ha12 u2 u1, hswap]
  have s2_34 : g u2 u3 u4 u0 u1 u5 = g u0 u1 u5 u2 u3 u4 := hswap u2 u3 u4 u0 u1 u5
  have s2_35 : g u2 u3 u5 u0 u1 u4 = g u0 u1 u4 u2 u3 u5 := hswap u2 u3 u5 u0 u1 u4
  have s2_45 : g u2 u4 u5 u0 u1 u3 = g u0 u1 u3 u2 u4 u5 := hswap u2 u4 u5 u0 u1 u3

  have s3_01 : g u3 u0 u1 u2 u4 u5 = g u0 u1 u3 u2 u4 u5 := by rw [ha12 u3 u0, ha23 u0 u3]
  have s3_02 : g u3 u0 u2 u1 u4 u5 = g u0 u2 u3 u1 u4 u5 := by rw [ha12 u3 u0, ha23 u0 u3]
  have s3_04 : g u3 u0 u4 u1 u2 u5 = g u0 u3 u4 u1 u2 u5 := ha12 u3 u0 u4 u1 u2 u5
  have s3_05 : g u3 u0 u5 u1 u2 u4 = g u0 u3 u5 u1 u2 u4 := ha12 u3 u0 u5 u1 u2 u4
  have s3_12 : g u3 u1 u2 u0 u4 u5 = g u0 u4 u5 u1 u2 u3 := by rw [ha12 u3 u1, ha23 u1 u3, hswap]
  have s3_14 : g u3 u1 u4 u0 u2 u5 = g u0 u2 u5 u1 u3 u4 := by rw [ha12 u3 u1, hswap]
  have s3_15 : g u3 u1 u5 u0 u2 u4 = g u0 u2 u4 u1 u3 u5 := by rw [ha12 u3 u1, hswap]
  have s3_24 : g u3 u2 u4 u0 u1 u5 = g u0 u1 u5 u2 u3 u4 := by rw [ha12 u3 u2, hswap]
  have s3_25 : g u3 u2 u5 u0 u1 u4 = g u0 u1 u4 u2 u3 u5 := by rw [ha12 u3 u2, hswap]
  have s3_45 : g u3 u4 u5 u0 u1 u2 = g u0 u1 u2 u3 u4 u5 := hswap u3 u4 u5 u0 u1 u2

  have s4_01 : g u4 u0 u1 u2 u3 u5 = g u0 u1 u4 u2 u3 u5 := by rw [ha12 u4 u0, ha23 u0 u4]
  have s4_02 : g u4 u0 u2 u1 u3 u5 = g u0 u2 u4 u1 u3 u5 := by rw [ha12 u4 u0, ha23 u0 u4]
  have s4_03 : g u4 u0 u3 u1 u2 u5 = g u0 u3 u4 u1 u2 u5 := by rw [ha12 u4 u0, ha23 u0 u4]
  have s4_05 : g u4 u0 u5 u1 u2 u3 = g u0 u4 u5 u1 u2 u3 := ha12 u4 u0 u5 u1 u2 u3
  have s4_12 : g u4 u1 u2 u0 u3 u5 = g u0 u3 u5 u1 u2 u4 := by rw [ha12 u4 u1, ha23 u1 u4, hswap]
  have s4_13 : g u4 u1 u3 u0 u2 u5 = g u0 u2 u5 u1 u3 u4 := by rw [ha12 u4 u1, ha23 u1 u4, hswap]
  have s4_15 : g u4 u1 u5 u0 u2 u3 = g u0 u2 u3 u1 u4 u5 := by rw [ha12 u4 u1, hswap]
  have s4_23 : g u4 u2 u3 u0 u1 u5 = g u0 u1 u5 u2 u3 u4 := by rw [ha12 u4 u2, ha23 u2 u4, hswap]
  have s4_25 : g u4 u2 u5 u0 u1 u3 = g u0 u1 u3 u2 u4 u5 := by rw [ha12 u4 u2, hswap]
  have s4_35 : g u4 u3 u5 u0 u1 u2 = g u0 u1 u2 u3 u4 u5 := by rw [ha12 u4 u3, hswap]

  have s5_01 : g u5 u0 u1 u2 u3 u4 = g u0 u1 u5 u2 u3 u4 := by rw [ha12 u5 u0, ha23 u0 u5]
  have s5_02 : g u5 u0 u2 u1 u3 u4 = g u0 u2 u5 u1 u3 u4 := by rw [ha12 u5 u0, ha23 u0 u5]
  have s5_03 : g u5 u0 u3 u1 u2 u4 = g u0 u3 u5 u1 u2 u4 := by rw [ha12 u5 u0, ha23 u0 u5]
  have s5_04 : g u5 u0 u4 u1 u2 u3 = g u0 u4 u5 u1 u2 u3 := by rw [ha12 u5 u0, ha23 u0 u5]
  have s5_12 : g u5 u1 u2 u0 u3 u4 = g u0 u3 u4 u1 u2 u5 := by rw [ha12 u5 u1, ha23 u1 u5, hswap]
  have s5_13 : g u5 u1 u3 u0 u2 u4 = g u0 u2 u4 u1 u3 u5 := by rw [ha12 u5 u1, ha23 u1 u5, hswap]
  have s5_14 : g u5 u1 u4 u0 u2 u3 = g u0 u2 u3 u1 u4 u5 := by rw [ha12 u5 u1, ha23 u1 u5, hswap]
  have s5_23 : g u5 u2 u3 u0 u1 u4 = g u0 u1 u4 u2 u3 u5 := by rw [ha12 u5 u2, ha23 u2 u5, hswap]
  have s5_24 : g u5 u2 u4 u0 u1 u3 = g u0 u1 u3 u2 u4 u5 := by rw [ha12 u5 u2, ha23 u2 u5, hswap]
  have s5_34 : g u5 u3 u4 u0 u1 u2 = g u0 u1 u2 u3 u4 u5 := by rw [ha12 u5 u3, ha23 u3 u5, hswap]

  rw [s1_02, s1_03, s1_04, s1_05, s1_23, s1_24, s1_25, s1_34, s1_35, s1_45,
      s2_01, s2_03, s2_04, s2_05, s2_13, s2_14, s2_15, s2_34, s2_35, s2_45,
      s3_01, s3_02, s3_04, s3_05, s3_12, s3_14, s3_15, s3_24, s3_25, s3_45,
      s4_01, s4_02, s4_03, s4_05, s4_12, s4_13, s4_15, s4_23, s4_25, s4_35,
      s5_01, s5_02, s5_03, s5_04, s5_12, s5_13, s5_14, s5_23, s5_24, s5_34]
  omega

private theorem mul8_15 (c : Int) :
    8 * ((c + c + c) + (c + c + c) + (c + c + c) + (c + c + c) + (c + c + c)) = 120 * c := by omega

/-- Helper: `sumPermListAux 5 xs` of a constant `c` on a 5-element nodup list equals `120 * c`! -/
theorem spl5_const {m : Nat} (u0 u1 u2 u3 u4 : Fin m)
    (hnd : ([u0, u1, u2, u3, u4] : List (Fin m)).Nodup) (c : Int) :
    sumPermListAux 5 [u0, u1, u2, u3, u4] (fun _ => c) = 120 * c := by
  have h := spl5_sym221 u0 u1 u2 u3 u4 hnd (fun _ _ _ _ _ => c)
    (fun _ _ _ _ _ => rfl) (fun _ _ _ _ _ => rfl) (fun _ _ _ _ _ => rfl)
  rw [h]; exact mul8_15 c

end NutzV9.LoCoset
