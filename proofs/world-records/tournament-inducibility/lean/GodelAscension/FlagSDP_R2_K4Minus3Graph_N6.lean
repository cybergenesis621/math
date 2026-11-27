/-
  AUTONOMOUSLY COMPILED BY GODEL-ASCENSION ROUND 2 (0-LLM, O(nnz) Sparse CoreKernel Compiler)
  Certificate kind: ldlt_gram (precomputed-Q + O(nnz) sparseSymDot + chunked decide) | G=106, B=2792508594871, denom=768, blocks=8
  Target rational bound: 2792508594871/9375000000000
  Theory: k4minus_3graph_n6
  Kernel guarantee: ZERO Mathlib, ZERO sorry, ZERO native_decide!
-/
import GodelAscension.CoreKernel

namespace GodelAscension.FlagSDP_R2_K4Minus3Graph_N6

open GodelAscension.CoreKernel

structure SE where
  r : Nat
  c : Nat
  v : Int

def symEntry (e : SE) (i j : Nat) : Int :=
  (if e.r = i ∧ e.c = j then e.v else 0) +
  (if e.r = e.c then 0 else if e.c = i ∧ e.r = j then e.v else 0)

def sparseSymAt : List SE → Nat → Nat → Int
  | [], _, _ => 0
  | e :: rest, i, j => symEntry e i j + sparseSymAt rest i j

def sparseSymDot (d : Nat) (Q : Fin d → Fin d → Int) : List SE → Int
  | [] => 0
  | e :: rest =>
    (if hr : e.r < d then
      (if hc : e.c < d then
        Q ⟨e.r, hr⟩ ⟨e.c, hc⟩ * (if e.r = e.c then e.v else 2 * e.v)
       else 0)
     else 0) +
    sparseSymDot d Q rest

theorem sumInt_delta_1d {d : Nat} (f : Fin d → Int) (r : Nat) :
    sumInt (fun i : Fin d => if r = i.val then f i else 0) =
    if hr : r < d then f ⟨r, hr⟩ else 0 := by
  have aux : ∀ (k : Nat) (hk : k ≤ d),
      sumInt (k := k) (fun i : Fin k => if r = i.val then f ⟨i.val, Nat.lt_of_lt_of_le i.isLt hk⟩ else 0) =
      if hr : r < k then f ⟨r, Nat.lt_of_lt_of_le hr hk⟩ else 0 := by
    intro k hk
    induction k with
    | zero => simp [sumInt]
    | succ m ih =>
      simp only [sumInt, Fin.val_castSucc, Fin.val_last]
      rw [ih (Nat.le_of_succ_le hk)]
      by_cases hlt : r < m
      · have hne : ¬ r = m := by omega
        have hlt1 : r < m + 1 := by omega
        simp [hlt, hne, hlt1]
      · by_cases heq : r = m
        · have hlt1 : r < m + 1 := by omega
          have hfin : (⟨m, hk⟩ : Fin d) = ⟨r, Nat.lt_of_lt_of_le hlt1 hk⟩ := Fin.ext heq.symm
          simp [hlt, heq, hlt1, hfin]
        · have hge1 : ¬ r < m + 1 := by omega
          simp [hlt, heq, hge1]
  exact aux d (Nat.le_refl d)

theorem sumInt_delta_2d {d : Nat} (Q : Fin d → Fin d → Int) (r c : Nat) (v : Int) :
    sumInt (fun i : Fin d => sumInt (fun j : Fin d => Q i j * (if r = i.val ∧ c = j.val then v else 0))) =
    if hr : r < d then (if hc : c < d then Q ⟨r, hr⟩ ⟨c, hc⟩ * v else 0) else 0 := by
  have hinner : ∀ i : Fin d,
      sumInt (fun j : Fin d => Q i j * (if r = i.val ∧ c = j.val then v else 0)) =
      if r = i.val then (if hc : c < d then Q i ⟨c, hc⟩ * v else 0) else 0 := by
    intro i
    by_cases hri : r = i.val
    · simp only [hri, true_and, ↓reduceIte]
      have hrewrite :
          sumInt (fun j : Fin d => Q i j * (if c = j.val then v else 0)) =
          sumInt (fun j : Fin d => if c = j.val then Q i j * v else 0) := by
        apply sumInt_congr; intro j
        by_cases hcj : c = j.val <;> simp [hcj]
      rw [hrewrite]
      exact sumInt_delta_1d (fun j => Q i j * v) c
    · simp only [hri, false_and, ↓reduceIte]
      have h0 : sumInt (fun j : Fin d => Q i j * 0) = sumInt (k := d) (fun _ => 0) := by
        apply sumInt_congr; intro j; exact Int.mul_zero _
      rw [h0, sumInt_zero]
  have houter :
      sumInt (fun i : Fin d => sumInt (fun j : Fin d => Q i j * (if r = i.val ∧ c = j.val then v else 0))) =
      sumInt (fun i : Fin d => if r = i.val then (if hc : c < d then Q i ⟨c, hc⟩ * v else 0) else 0) :=
    sumInt_congr hinner
  rw [houter]
  exact sumInt_delta_1d (fun i => if hc : c < d then Q i ⟨c, hc⟩ * v else 0) r

theorem sumInt_symEntry {d : Nat} (Q : Fin d → Fin d → Int) (hQsym : ∀ i j : Fin d, Q i j = Q j i) (e : SE) :
    sumInt (fun i : Fin d => sumInt (fun j : Fin d => Q i j * symEntry e i.val j.val)) =
    if hr : e.r < d then
      (if hc : e.c < d then Q ⟨e.r, hr⟩ ⟨e.c, hc⟩ * (if e.r = e.c then e.v else 2 * e.v) else 0)
    else 0 := by
  have hsplit :
      sumInt (fun i : Fin d => sumInt (fun j : Fin d => Q i j * symEntry e i.val j.val)) =
      sumInt (fun i : Fin d => sumInt (fun j : Fin d => Q i j * (if e.r = i.val ∧ e.c = j.val then e.v else 0))) +
      sumInt (fun i : Fin d => sumInt (fun j : Fin d => Q i j * (if e.r = e.c then 0 else if e.c = i.val ∧ e.r = j.val then e.v else 0))) := by
    rw [← sumInt_add]
    apply sumInt_congr; intro i
    rw [← sumInt_add]
    apply sumInt_congr; intro j
    unfold symEntry
    exact Int.mul_add _ _ _
  rw [hsplit, sumInt_delta_2d Q e.r e.c e.v]
  by_cases hrc : e.r = e.c
  · simp only [hrc, ↓reduceIte]
    have h0 : sumInt (fun i : Fin d => sumInt (fun j : Fin d => Q i j * 0)) = sumInt (k := d) (fun _ => 0) := by
      apply sumInt_congr; intro i
      have hi : sumInt (fun j : Fin d => Q i j * 0) = sumInt (k := d) (fun _ => 0) := by
        apply sumInt_congr; intro j; exact Int.mul_zero _
      rw [hi, sumInt_zero]
    rw [h0, sumInt_zero, Int.add_zero]
  · simp only [hrc, ↓reduceIte]
    rw [sumInt_delta_2d Q e.c e.r e.v]
    by_cases hr : e.r < d
    · by_cases hc : e.c < d
      · simp only [hr, hc, ↓reduceDIte]
        rw [hQsym ⟨e.c, hc⟩ ⟨e.r, hr⟩]
        have h2 : Q ⟨e.r, hr⟩ ⟨e.c, hc⟩ * (2 * e.v) = Q ⟨e.r, hr⟩ ⟨e.c, hc⟩ * e.v + Q ⟨e.r, hr⟩ ⟨e.c, hc⟩ * e.v := by
          have : 2 * e.v = e.v + e.v := by omega
          rw [this, Int.mul_add]
        exact h2.symm
      · simp [hr, hc]
    · by_cases hc : e.c < d <;> simp [hr, hc]

theorem sumInt_sparseSymAt {d : Nat} (Q : Fin d → Fin d → Int) (hQsym : ∀ i j : Fin d, Q i j = Q j i) :
    ∀ (l : List SE),
      sumInt (fun i : Fin d => sumInt (fun j : Fin d => Q i j * sparseSymAt l i.val j.val)) =
      sparseSymDot d Q l
  | [] => by
    simp only [sparseSymAt, sparseSymDot]
    have h0 : sumInt (fun i : Fin d => sumInt (fun j : Fin d => Q i j * 0)) = sumInt (k := d) (fun _ => 0) := by
      apply sumInt_congr; intro i
      have hi : sumInt (fun j : Fin d => Q i j * 0) = sumInt (k := d) (fun _ => 0) := by
        apply sumInt_congr; intro j; exact Int.mul_zero _
      rw [hi, sumInt_zero]
    rw [h0, sumInt_zero]
  | e :: rest => by
    simp only [sparseSymAt, sparseSymDot]
    have hsplit :
        sumInt (fun i : Fin d => sumInt (fun j : Fin d => Q i j * (symEntry e i.val j.val + sparseSymAt rest i.val j.val))) =
        sumInt (fun i : Fin d => sumInt (fun j : Fin d => Q i j * symEntry e i.val j.val)) +
        sumInt (fun i : Fin d => sumInt (fun j : Fin d => Q i j * sparseSymAt rest i.val j.val)) := by
      rw [← sumInt_add]
      apply sumInt_congr; intro i
      rw [← sumInt_add]
      apply sumInt_congr; intro j
      exact Int.mul_add _ _ _
    rw [hsplit, sumInt_symEntry Q hQsym e, sumInt_sparseSymAt Q hQsym rest]

theorem matBlockQ_symm {G : Nat} (b : LdltMatBlock G) (i j : Fin b.dim) :
    matBlockQ b i j = matBlockQ b j i := by
  unfold matBlockQ
  apply sumInt_congr; intro k
  rw [Int.mul_assoc, Int.mul_comm (b.L i k) (b.L j k), ← Int.mul_assoc]

def checkRange {G : Nat} (P : Fin G → Prop) [DecidablePred P]
    (lo len : Nat) (hle : lo + len ≤ G) : Bool :=
  allFin len (fun t => decide (P ⟨lo + t.val, Nat.lt_of_lt_of_le (Nat.add_lt_add_left t.isLt lo) hle⟩))

theorem checkRange_sound {G : Nat} (P : Fin G → Prop) [DecidablePred P]
    (lo len : Nat) (hle : lo + len ≤ G)
    (hchk : checkRange P lo len hle = true)
    (g : Fin G) (h1 : lo ≤ g.val) (h2 : g.val < lo + len) : P g := by
  unfold checkRange at hchk
  have ht := of_decide_eq_true ((allFin_true_iff.mp hchk) ⟨g.val - lo, by omega⟩)
  have hfin : (⟨lo + (g.val - lo), Nat.lt_of_lt_of_le (Nat.add_lt_add_left (by omega : g.val - lo < len) lo) hle⟩ : Fin G) = g := by
    apply Fin.ext; dsimp; omega
  rwa [hfin] at ht

def certObj : Fin 106 → Int :=
  fun g => match g.val with | 1 => 720000000000000 | 2 => 1440000000000000 | 3 => 1440000000000000 | 4 => 2160000000000000 | 5 => 2160000000000000 | 6 => 2880000000000000 | 7 => 2880000000000000 | 8 => 1800000000000000 | 9 => 2160000000000000 | 10 => 1080000000000000 | 11 => 1440000000000000 | 12 => 2880000000000000 | 13 => 2160000000000000 | 14 => 1800000000000000 | 15 => 2520000000000000 | 16 => 2520000000000000 | 17 => 1800000000000000 | 18 => 2520000000000000 | 19 => 2160000000000000 | 20 => 2520000000000000 | 21 => 720000000000000 | 22 => 1080000000000000 | 23 => 2160000000000000 | 24 => 1440000000000000 | 25 => 1800000000000000 | 26 => 1800000000000000 | 27 => 2160000000000000 | 28 => 2520000000000000 | 29 => 1800000000000000 | 30 => 2520000000000000 | 31 => 1080000000000000 | 32 => 1440000000000000 | 33 => 1440000000000000 | 34 => 1800000000000000 | 35 => 1800000000000000 | 36 => 2160000000000000 | 37 => 2160000000000000 | 38 => 2160000000000000 | 39 => 2160000000000000 | 40 => 2160000000000000 | 41 => 2520000000000000 | 42 => 1800000000000000 | 43 => 2520000000000000 | 44 => 2520000000000000 | 45 => 2880000000000000 | 46 => 2160000000000000 | 47 => 2520000000000000 | 48 => 2880000000000000 | 49 => 2520000000000000 | 50 => 2880000000000000 | 51 => 2880000000000000 | 52 => 3240000000000000 | 53 => 3600000000000000 | 54 => 1800000000000000 | 55 => 2520000000000000 | 56 => 1800000000000000 | 57 => 2160000000000000 | 58 => 1440000000000000 | 59 => 2160000000000000 | 60 => 2160000000000000 | 61 => 2160000000000000 | 62 => 2520000000000000 | 63 => 1440000000000000 | 64 => 1800000000000000 | 65 => 2160000000000000 | 66 => 2520000000000000 | 67 => 2160000000000000 | 68 => 2160000000000000 | 69 => 1440000000000000 | 70 => 1440000000000000 | 71 => 2160000000000000 | 72 => 1800000000000000 | 73 => 2160000000000000 | 74 => 1800000000000000 | 75 => 2160000000000000 | 76 => 360000000000000 | 77 => 1080000000000000 | 78 => 1800000000000000 | 79 => 1800000000000000 | 80 => 1800000000000000 | 81 => 2520000000000000 | 82 => 1440000000000000 | 83 => 1800000000000000 | 84 => 2520000000000000 | 85 => 2520000000000000 | 86 => 2520000000000000 | 87 => 1800000000000000 | 88 => 2160000000000000 | 89 => 1800000000000000 | 90 => 1080000000000000 | 91 => 1440000000000000 | 92 => 1800000000000000 | 93 => 1800000000000000 | 94 => 720000000000000 | 95 => 1440000000000000 | 96 => 1440000000000000 | 97 => 2160000000000000 | 98 => 2160000000000000 | 99 => 2160000000000000 | 100 => 2160000000000000 | 101 => 1080000000000000 | 102 => 1440000000000000 | 103 => 1440000000000000 | 104 => 1800000000000000 | 105 => 2160000000000000 | _ => 0

def entries_0 : Fin 106 → List SE :=
  fun g => match g.val with
  | 0 => [SE.mk 0 0 180]
  | 1 => [SE.mk 0 0 72, SE.mk 0 1 36, SE.mk 4 4 36]
  | 2 => [SE.mk 0 0 24, SE.mk 0 1 32, SE.mk 0 2 4, SE.mk 1 1 16, SE.mk 3 3 4, SE.mk 4 4 32, SE.mk 4 5 16]
  | 3 => [SE.mk 0 0 12, SE.mk 0 1 24, SE.mk 1 4 48, SE.mk 4 4 24]
  | 4 => [SE.mk 0 0 12, SE.mk 0 1 12, SE.mk 0 2 12, SE.mk 1 1 24, SE.mk 3 3 12, SE.mk 4 4 12, SE.mk 4 5 24, SE.mk 5 5 24]
  | 5 => [SE.mk 0 1 12, SE.mk 1 1 16, SE.mk 1 4 24, SE.mk 1 5 8, SE.mk 2 4 8, SE.mk 3 5 8, SE.mk 4 4 12, SE.mk 4 5 16]
  | 6 => [SE.mk 0 0 12, SE.mk 0 2 24, SE.mk 3 3 24, SE.mk 5 5 96]
  | 7 => [SE.mk 0 1 8, SE.mk 0 2 4, SE.mk 1 5 16, SE.mk 2 4 16, SE.mk 3 3 4, SE.mk 3 5 16, SE.mk 4 4 8, SE.mk 5 5 48]
  | 8 => [SE.mk 0 1 12, SE.mk 0 4 8, SE.mk 0 5 4, SE.mk 1 1 16, SE.mk 1 3 2, SE.mk 1 4 36, SE.mk 2 3 2, SE.mk 2 4 2, SE.mk 4 4 8, SE.mk 4 5 12]
  | 9 => [SE.mk 1 1 24, SE.mk 1 4 48, SE.mk 2 3 6, SE.mk 4 5 24]
  | 10 => [SE.mk 0 0 24, SE.mk 0 1 30, SE.mk 0 4 18, SE.mk 1 4 24, SE.mk 4 4 12]
  | 11 => [SE.mk 0 0 8, SE.mk 0 1 22, SE.mk 0 4 14, SE.mk 0 5 4, SE.mk 1 1 8, SE.mk 1 3 2, SE.mk 1 4 28, SE.mk 2 4 2, SE.mk 4 4 12, SE.mk 4 5 4]
  | 12 => [SE.mk 1 1 12, SE.mk 1 4 12, SE.mk 1 5 12, SE.mk 2 3 6, SE.mk 2 4 12, SE.mk 3 5 12, SE.mk 4 5 12, SE.mk 5 5 36]
  | 13 => [SE.mk 0 1 10, SE.mk 0 2 2, SE.mk 0 4 6, SE.mk 0 5 6, SE.mk 1 1 16, SE.mk 1 3 2, SE.mk 1 4 12, SE.mk 1 5 8, SE.mk 2 4 8, SE.mk 3 4 2, SE.mk 3 5 6, SE.mk 4 4 8, SE.mk 4 5 12, SE.mk 5 5 8]
  | 14 => [SE.mk 0 0 4, SE.mk 0 1 18, SE.mk 0 2 2, SE.mk 0 4 8, SE.mk 0 5 4, SE.mk 1 1 16, SE.mk 1 4 16, SE.mk 1 5 4, SE.mk 2 4 4, SE.mk 3 4 2, SE.mk 3 5 4, SE.mk 4 4 12, SE.mk 4 5 12]
  | 15 => [SE.mk 0 1 8, SE.mk 0 2 4, SE.mk 0 4 4, SE.mk 0 5 8, SE.mk 1 1 12, SE.mk 1 2 2, SE.mk 1 4 4, SE.mk 1 5 4, SE.mk 2 4 6, SE.mk 2 5 4, SE.mk 3 3 4, SE.mk 3 5 12, SE.mk 4 5 16, SE.mk 5 5 20]
  | 16 => [SE.mk 0 1 4, SE.mk 0 2 2, SE.mk 0 4 2, SE.mk 0 5 4, SE.mk 1 1 12, SE.mk 1 3 2, SE.mk 1 4 12, SE.mk 1 5 12, SE.mk 2 3 2, SE.mk 2 4 10, SE.mk 3 4 2, SE.mk 3 5 8, SE.mk 4 4 4, SE.mk 4 5 12, SE.mk 5 5 20]
  | 17 => [SE.mk 0 1 14, SE.mk 0 3 2, SE.mk 0 4 12, SE.mk 0 5 8, SE.mk 1 1 12, SE.mk 1 3 4, SE.mk 1 4 20, SE.mk 1 5 4, SE.mk 2 4 6, SE.mk 4 4 8, SE.mk 4 5 8, SE.mk 5 5 4]
  | 18 => [SE.mk 0 1 6, SE.mk 0 2 2, SE.mk 0 3 2, SE.mk 0 4 2, SE.mk 0 5 12, SE.mk 1 1 4, SE.mk 1 2 2, SE.mk 1 3 2, SE.mk 1 4 8, SE.mk 1 5 8, SE.mk 2 3 2, SE.mk 2 4 6, SE.mk 2 5 4, SE.mk 3 4 2, SE.mk 3 5 8, SE.mk 4 5 12, SE.mk 5 5 20]
  | 19 => [SE.mk 0 1 12, SE.mk 0 4 4, SE.mk 0 5 8, SE.mk 1 1 8, SE.mk 1 2 4, SE.mk 1 4 20, SE.mk 1 5 4, SE.mk 2 3 2, SE.mk 2 4 2, SE.mk 2 5 2, SE.mk 3 4 2, SE.mk 3 5 6, SE.mk 4 5 20]
  | 20 => [SE.mk 0 1 6, SE.mk 0 3 6, SE.mk 0 5 24, SE.mk 1 3 12, SE.mk 2 4 6, SE.mk 2 5 12, SE.mk 4 5 12, SE.mk 5 5 24]
  | 21 => [SE.mk 0 0 56, SE.mk 0 1 28, SE.mk 0 4 24, SE.mk 1 4 8, SE.mk 4 4 4]
  | 22 => [SE.mk 0 0 24, SE.mk 0 1 26, SE.mk 0 3 2, SE.mk 0 4 28, SE.mk 0 5 4, SE.mk 1 1 8, SE.mk 1 4 8, SE.mk 2 4 2, SE.mk 4 5 4]
  | 23 => [SE.mk 0 0 8, SE.mk 0 1 8, SE.mk 0 2 8, SE.mk 0 4 4, SE.mk 0 5 8, SE.mk 1 1 20, SE.mk 1 4 4, SE.mk 1 5 4, SE.mk 2 4 4, SE.mk 3 3 4, SE.mk 3 4 4, SE.mk 3 5 4, SE.mk 4 4 8, SE.mk 4 5 12, SE.mk 5 5 20]
  | 24 => [SE.mk 0 0 20, SE.mk 0 1 24, SE.mk 0 2 4, SE.mk 0 4 8, SE.mk 0 5 4, SE.mk 1 1 8, SE.mk 1 4 12, SE.mk 1 5 4, SE.mk 3 4 4, SE.mk 4 4 16, SE.mk 4 5 8]
  | 25 => [SE.mk 0 0 8, SE.mk 0 1 14, SE.mk 0 2 4, SE.mk 0 3 2, SE.mk 0 4 10, SE.mk 0 5 10, SE.mk 1 1 16, SE.mk 1 4 8, SE.mk 1 5 4, SE.mk 2 4 4, SE.mk 3 4 4, SE.mk 3 5 2, SE.mk 4 4 8, SE.mk 4 5 8, SE.mk 5 5 8]
  | 26 => [SE.mk 0 1 10, SE.mk 0 3 10, SE.mk 0 4 20, SE.mk 0 5 20, SE.mk 1 1 20, SE.mk 2 4 10, SE.mk 5 5 20]
  | 27 => [SE.mk 0 1 6, SE.mk 0 4 2, SE.mk 0 5 4, SE.mk 1 1 12, SE.mk 1 3 6, SE.mk 1 4 28, SE.mk 1 5 8, SE.mk 2 3 2, SE.mk 2 4 6, SE.mk 4 4 8, SE.mk 4 5 16, SE.mk 5 5 4]
  | 28 => [SE.mk 0 1 2, SE.mk 0 3 2, SE.mk 0 5 8, SE.mk 1 1 8, SE.mk 1 3 8, SE.mk 1 4 12, SE.mk 1 5 12, SE.mk 2 3 4, SE.mk 2 4 10, SE.mk 4 4 8, SE.mk 4 5 12, SE.mk 5 5 24]
  | 29 => [SE.mk 0 0 4, SE.mk 0 1 12, SE.mk 0 2 2, SE.mk 0 4 10, SE.mk 0 5 8, SE.mk 1 1 8, SE.mk 1 3 6, SE.mk 1 4 20, SE.mk 1 5 8, SE.mk 2 4 4, SE.mk 4 4 12, SE.mk 4 5 8]
  | 30 => [SE.mk 0 0 4, SE.mk 0 1 6, SE.mk 0 2 8, SE.mk 0 4 2, SE.mk 0 5 4, SE.mk 1 1 8, SE.mk 1 4 4, SE.mk 1 5 12, SE.mk 2 4 8, SE.mk 3 3 4, SE.mk 3 4 4, SE.mk 3 5 8, SE.mk 4 4 4, SE.mk 4 5 8, SE.mk 5 5 32]
  | 31 => [SE.mk 0 0 32, SE.mk 0 1 20, SE.mk 0 2 2, SE.mk 0 4 22, SE.mk 0 5 8, SE.mk 1 1 8, SE.mk 1 3 2, SE.mk 1 4 12, SE.mk 4 4 8]
  | 32 => [SE.mk 0 0 16, SE.mk 0 1 24, SE.mk 0 2 2, SE.mk 0 4 12, SE.mk 0 5 6, SE.mk 1 1 16, SE.mk 1 4 8, SE.mk 2 4 2, SE.mk 3 4 2, SE.mk 3 5 2, SE.mk 4 4 16, SE.mk 4 5 8]
  | 33 => [SE.mk 0 0 8, SE.mk 0 1 16, SE.mk 0 2 2, SE.mk 0 3 2, SE.mk 0 4 24, SE.mk 0 5 8, SE.mk 1 1 16, SE.mk 1 4 16, SE.mk 2 3 2, SE.mk 4 5 8]
  | 34 => [SE.mk 0 0 8, SE.mk 0 1 16, SE.mk 0 4 8, SE.mk 0 5 16, SE.mk 1 1 8, SE.mk 1 2 6, SE.mk 1 4 12, SE.mk 2 3 2, SE.mk 3 4 2, SE.mk 3 5 4, SE.mk 4 4 8, SE.mk 4 5 12]
  | 35 => [SE.mk 0 0 12, SE.mk 0 1 12, SE.mk 0 2 6, SE.mk 0 4 8, SE.mk 0 5 10, SE.mk 1 1 12, SE.mk 1 3 2, SE.mk 1 4 8, SE.mk 1 5 8, SE.mk 2 4 2, SE.mk 3 4 4, SE.mk 3 5 2, SE.mk 4 4 12, SE.mk 4 5 8, SE.mk 5 5 4]
  | 36 => [SE.mk 0 0 4, SE.mk 0 1 4, SE.mk 0 2 6, SE.mk 0 3 2, SE.mk 0 4 8, SE.mk 0 5 12, SE.mk 1 1 16, SE.mk 1 4 8, SE.mk 1 5 8, SE.mk 2 3 2, SE.mk 2 4 4, SE.mk 3 4 4, SE.mk 3 5 4, SE.mk 4 4 4, SE.mk 4 5 8, SE.mk 5 5 16]
  | 37 => [SE.mk 0 0 4, SE.mk 0 1 16, SE.mk 0 2 4, SE.mk 0 4 4, SE.mk 0 5 8, SE.mk 1 1 8, SE.mk 1 2 4, SE.mk 1 4 4, SE.mk 1 5 4, SE.mk 2 4 2, SE.mk 2 5 2, SE.mk 3 3 4, SE.mk 3 4 2, SE.mk 3 5 6, SE.mk 4 4 4, SE.mk 4 5 20, SE.mk 5 5 8]
  | 38 => [SE.mk 0 0 4, SE.mk 0 1 10, SE.mk 0 2 4, SE.mk 0 4 2, SE.mk 0 5 4, SE.mk 1 1 8, SE.mk 1 3 2, SE.mk 1 4 16, SE.mk 1 5 12, SE.mk 2 4 6, SE.mk 3 4 4, SE.mk 3 5 4, SE.mk 4 4 8, SE.mk 4 5 12, SE.mk 5 5 8]
  | 39 => [SE.mk 0 1 4, SE.mk 0 2 2, SE.mk 0 3 6, SE.mk 0 4 8, SE.mk 0 5 16, SE.mk 1 1 12, SE.mk 1 3 4, SE.mk 1 4 8, SE.mk 1 5 8, SE.mk 2 3 2, SE.mk 2 4 8, SE.mk 4 4 8, SE.mk 4 5 4, SE.mk 5 5 20]
  | 40 => [SE.mk 0 2 6, SE.mk 0 3 6, SE.mk 0 4 12, SE.mk 0 5 12, SE.mk 1 1 12, SE.mk 1 4 12, SE.mk 1 5 12, SE.mk 2 3 6, SE.mk 4 5 12, SE.mk 5 5 12]
  | 41 => [SE.mk 1 1 12, SE.mk 1 3 6, SE.mk 1 4 24, SE.mk 1 5 12, SE.mk 2 3 6, SE.mk 2 4 6, SE.mk 4 5 24, SE.mk 5 5 12]
  | 42 => [SE.mk 0 0 20, SE.mk 0 2 10, SE.mk 0 4 10, SE.mk 0 5 20, SE.mk 1 3 10, SE.mk 1 5 20, SE.mk 4 4 20]
  | 43 => [SE.mk 0 0 4, SE.mk 0 1 8, SE.mk 0 2 6, SE.mk 0 4 2, SE.mk 0 5 16, SE.mk 1 2 4, SE.mk 1 3 2, SE.mk 1 5 4, SE.mk 2 5 8, SE.mk 3 3 4, SE.mk 3 5 12, SE.mk 4 5 16, SE.mk 5 5 16]
  | 44 => [SE.mk 0 1 4, SE.mk 0 2 2, SE.mk 0 4 2, SE.mk 0 5 4, SE.mk 1 3 10, SE.mk 1 4 8, SE.mk 1 5 20, SE.mk 2 3 4, SE.mk 2 4 8, SE.mk 4 4 8, SE.mk 4 5 16, SE.mk 5 5 16]
  | 45 => [SE.mk 0 1 4, SE.mk 0 2 2, SE.mk 0 5 6, SE.mk 1 3 4, SE.mk 1 4 4, SE.mk 1 5 12, SE.mk 2 3 4, SE.mk 2 4 8, SE.mk 2 5 6, SE.mk 3 5 12, SE.mk 4 5 12, SE.mk 5 5 32]
  | 46 => [SE.mk 0 0 4, SE.mk 0 1 4, SE.mk 0 2 6, SE.mk 0 3 2, SE.mk 0 4 8, SE.mk 0 5 12, SE.mk 1 3 8, SE.mk 1 4 4, SE.mk 1 5 20, SE.mk 2 3 2, SE.mk 2 4 4, SE.mk 4 4 12, SE.mk 4 5 8, SE.mk 5 5 8]
  | 47 => [SE.mk 0 0 4, SE.mk 0 1 4, SE.mk 0 2 4, SE.mk 0 5 12, SE.mk 1 2 2, SE.mk 1 3 4, SE.mk 1 4 8, SE.mk 1 5 12, SE.mk 2 3 2, SE.mk 2 4 4, SE.mk 2 5 4, SE.mk 3 4 2, SE.mk 3 5 8, SE.mk 4 4 4, SE.mk 4 5 12, SE.mk 5 5 16]
  | 48 => [SE.mk 0 0 4, SE.mk 0 2 10, SE.mk 0 3 2, SE.mk 0 5 20, SE.mk 2 3 2, SE.mk 2 5 12, SE.mk 3 3 4, SE.mk 3 5 16, SE.mk 5 5 48]
  | 49 => [SE.mk 0 2 4, SE.mk 0 3 4, SE.mk 0 4 4, SE.mk 0 5 12, SE.mk 1 1 4, SE.mk 1 3 6, SE.mk 1 4 4, SE.mk 1 5 16, SE.mk 2 3 6, SE.mk 2 4 6, SE.mk 4 4 8, SE.mk 4 5 8, SE.mk 5 5 28]
  | 50 => [SE.mk 1 1 4, SE.mk 1 3 8, SE.mk 1 4 8, SE.mk 1 5 16, SE.mk 2 3 10, SE.mk 2 4 8, SE.mk 4 5 20, SE.mk 5 5 36]
  | 51 => [SE.mk 0 2 2, SE.mk 0 3 2, SE.mk 0 5 8, SE.mk 1 3 8, SE.mk 1 5 16, SE.mk 2 3 10, SE.mk 2 4 8, SE.mk 4 4 8, SE.mk 4 5 8, SE.mk 5 5 48]
  | 52 => [SE.mk 1 3 6, SE.mk 1 5 12, SE.mk 2 3 18, SE.mk 2 4 6, SE.mk 4 5 12, SE.mk 5 5 72]
  | 53 => [SE.mk 2 3 30, SE.mk 5 5 120]
  | 54 => [SE.mk 0 0 4, SE.mk 0 1 8, SE.mk 0 2 4, SE.mk 0 3 4, SE.mk 0 4 16, SE.mk 0 5 12, SE.mk 1 1 12, SE.mk 1 3 2, SE.mk 1 4 12, SE.mk 1 5 8, SE.mk 2 3 2, SE.mk 2 4 2, SE.mk 4 4 4, SE.mk 4 5 8, SE.mk 5 5 4]
  | 55 => [SE.mk 0 0 4, SE.mk 0 1 2, SE.mk 0 2 8, SE.mk 0 3 2, SE.mk 0 4 4, SE.mk 0 5 16, SE.mk 1 3 4, SE.mk 1 5 12, SE.mk 2 3 2, SE.mk 2 4 2, SE.mk 2 5 6, SE.mk 3 4 4, SE.mk 3 5 6, SE.mk 4 5 8, SE.mk 5 5 24]
  | 56 => [SE.mk 0 0 8, SE.mk 0 1 20, SE.mk 0 2 2, SE.mk 0 4 8, SE.mk 0 5 10, SE.mk 1 2 4, SE.mk 1 3 2, SE.mk 1 4 12, SE.mk 1 5 4, SE.mk 2 5 2, SE.mk 3 4 6, SE.mk 4 5 16]
  | 57 => [SE.mk 0 1 6, SE.mk 0 2 2, SE.mk 0 3 2, SE.mk 0 4 6, SE.mk 0 5 8, SE.mk 1 1 8, SE.mk 1 3 6, SE.mk 1 4 16, SE.mk 1 5 12, SE.mk 2 3 2, SE.mk 2 4 6, SE.mk 4 4 8, SE.mk 4 5 12, SE.mk 5 5 8]
  | 58 => [SE.mk 0 0 12, SE.mk 0 1 18, SE.mk 0 2 2, SE.mk 0 3 2, SE.mk 0 4 18, SE.mk 0 5 8, SE.mk 1 1 8, SE.mk 1 3 2, SE.mk 1 4 16, SE.mk 1 5 4, SE.mk 2 4 2, SE.mk 4 4 8, SE.mk 4 5 4]
  | 59 => [SE.mk 0 0 4, SE.mk 0 1 8, SE.mk 0 2 2, SE.mk 0 3 2, SE.mk 0 4 4, SE.mk 0 5 16, SE.mk 1 1 8, SE.mk 1 2 4, SE.mk 1 4 12, SE.mk 1 5 4, SE.mk 2 3 2, SE.mk 2 4 2, SE.mk 2 5 2, SE.mk 3 4 2, SE.mk 3 5 6, SE.mk 4 4 4, SE.mk 4 5 12, SE.mk 5 5 8]
  | 60 => [SE.mk 0 0 4, SE.mk 0 1 10, SE.mk 0 2 6, SE.mk 0 3 2, SE.mk 0 4 6, SE.mk 0 5 8, SE.mk 1 1 4, SE.mk 1 3 2, SE.mk 1 4 4, SE.mk 1 5 16, SE.mk 2 4 6, SE.mk 3 4 4, SE.mk 3 5 4, SE.mk 4 4 8, SE.mk 4 5 8, SE.mk 5 5 12]
  | 61 => [SE.mk 0 0 4, SE.mk 0 1 10, SE.mk 0 2 4, SE.mk 0 4 6, SE.mk 0 5 12, SE.mk 1 1 4, SE.mk 1 2 2, SE.mk 1 3 4, SE.mk 1 4 8, SE.mk 1 5 8, SE.mk 2 4 2, SE.mk 2 5 4, SE.mk 3 4 4, SE.mk 3 5 4, SE.mk 4 5 16, SE.mk 5 5 4]
  | 62 => [SE.mk 0 0 4, SE.mk 0 1 8, SE.mk 0 2 8, SE.mk 0 3 2, SE.mk 0 4 2, SE.mk 0 5 12, SE.mk 1 2 2, SE.mk 1 5 8, SE.mk 2 4 4, SE.mk 2 5 4, SE.mk 3 3 4, SE.mk 3 4 4, SE.mk 3 5 8, SE.mk 4 5 8, SE.mk 5 5 32]
  | 63 => [SE.mk 0 0 24, SE.mk 0 1 8, SE.mk 0 2 6, SE.mk 0 3 2, SE.mk 0 4 16, SE.mk 0 5 16, SE.mk 1 1 8, SE.mk 1 3 4, SE.mk 1 4 8, SE.mk 1 5 8, SE.mk 4 4 12]
  | 64 => [SE.mk 0 0 12, SE.mk 0 1 8, SE.mk 0 2 4, SE.mk 0 3 6, SE.mk 0 4 10, SE.mk 0 5 20, SE.mk 1 2 2, SE.mk 1 3 4, SE.mk 1 4 8, SE.mk 1 5 8, SE.mk 2 5 4, SE.mk 4 4 4, SE.mk 4 5 8]
  | 65 => [SE.mk 0 0 4, SE.mk 0 1 4, SE.mk 0 2 6, SE.mk 0 3 8, SE.mk 0 4 8, SE.mk 0 5 18, SE.mk 1 3 4, SE.mk 1 4 4, SE.mk 1 5 12, SE.mk 2 3 2, SE.mk 2 5 6, SE.mk 4 5 12, SE.mk 5 5 8]
  | 66 => [SE.mk 0 1 6, SE.mk 0 5 6, SE.mk 1 3 12, SE.mk 1 4 12, SE.mk 1 5 12, SE.mk 2 3 2, SE.mk 2 4 6, SE.mk 2 5 6, SE.mk 4 5 24, SE.mk 5 5 8]
  | 67 => [SE.mk 0 0 12, SE.mk 0 1 4, SE.mk 0 2 8, SE.mk 0 4 4, SE.mk 0 5 20, SE.mk 1 2 2, SE.mk 1 3 6, SE.mk 1 5 12, SE.mk 2 5 4, SE.mk 3 4 4, SE.mk 3 5 4, SE.mk 4 4 8, SE.mk 4 5 8, SE.mk 5 5 8]
  | 68 => [SE.mk 0 1 10, SE.mk 0 3 4, SE.mk 0 4 6, SE.mk 0 5 16, SE.mk 1 2 2, SE.mk 1 3 8, SE.mk 1 4 8, SE.mk 1 5 8, SE.mk 2 4 6, SE.mk 2 5 4, SE.mk 4 4 4, SE.mk 4 5 12, SE.mk 5 5 8]
  | 69 => [SE.mk 0 0 12, SE.mk 0 1 16, SE.mk 0 2 2, SE.mk 0 3 6, SE.mk 0 4 24, SE.mk 0 5 12, SE.mk 1 1 12, SE.mk 1 4 4, SE.mk 1 5 4, SE.mk 2 4 4, SE.mk 4 5 4, SE.mk 5 5 4]
  | 70 => [SE.mk 0 0 28, SE.mk 0 1 8, SE.mk 0 2 8, SE.mk 0 3 8, SE.mk 0 4 16, SE.mk 0 5 16, SE.mk 1 5 16, SE.mk 4 4 8]
  | 71 => [SE.mk 0 0 12, SE.mk 0 1 12, SE.mk 0 2 12, SE.mk 1 4 8, SE.mk 1 5 16, SE.mk 3 3 4, SE.mk 3 4 8, SE.mk 4 4 4, SE.mk 4 5 16, SE.mk 5 5 16]
  | 72 => [SE.mk 0 0 4, SE.mk 0 1 14, SE.mk 0 2 4, SE.mk 0 3 4, SE.mk 0 4 14, SE.mk 0 5 8, SE.mk 1 3 4, SE.mk 1 4 8, SE.mk 1 5 16, SE.mk 2 4 4, SE.mk 4 4 8, SE.mk 4 5 8]
  | 73 => [SE.mk 0 1 12, SE.mk 1 3 8, SE.mk 1 4 24, SE.mk 1 5 16, SE.mk 2 4 8, SE.mk 4 4 12, SE.mk 4 5 16]
  | 74 => [SE.mk 0 0 12, SE.mk 0 1 8, SE.mk 0 2 4, SE.mk 0 3 12, SE.mk 0 4 12, SE.mk 0 5 24, SE.mk 1 2 2, SE.mk 1 5 8, SE.mk 2 4 2, SE.mk 2 5 4, SE.mk 4 5 4, SE.mk 5 5 8]
  | 75 => [SE.mk 0 0 12, SE.mk 0 2 6, SE.mk 0 3 18, SE.mk 0 5 36, SE.mk 2 5 12, SE.mk 5 5 24]
  | 76 => [SE.mk 0 0 108, SE.mk 0 1 18, SE.mk 0 4 18]
  | 77 => [SE.mk 0 0 40, SE.mk 0 1 30, SE.mk 0 2 2, SE.mk 0 4 8, SE.mk 0 5 4, SE.mk 1 1 8, SE.mk 1 4 4, SE.mk 3 4 2, SE.mk 4 4 24, SE.mk 4 5 4]
  | 78 => [SE.mk 0 0 16, SE.mk 0 1 18, SE.mk 0 2 8, SE.mk 0 4 2, SE.mk 0 5 4, SE.mk 1 1 16, SE.mk 1 4 4, SE.mk 1 5 4, SE.mk 3 3 4, SE.mk 3 4 4, SE.mk 4 4 16, SE.mk 4 5 16, SE.mk 5 5 8]
  | 79 => [SE.mk 0 0 4, SE.mk 0 1 14, SE.mk 0 4 2, SE.mk 0 5 4, SE.mk 1 1 8, SE.mk 1 3 4, SE.mk 1 4 36, SE.mk 1 5 4, SE.mk 2 4 4, SE.mk 4 4 16, SE.mk 4 5 8]
  | 80 => [SE.mk 0 0 8, SE.mk 0 1 28, SE.mk 0 4 4, SE.mk 0 5 8, SE.mk 1 1 8, SE.mk 1 2 6, SE.mk 2 4 2, SE.mk 3 3 4, SE.mk 3 5 4, SE.mk 4 4 16, SE.mk 4 5 20]
  | 81 => [SE.mk 0 1 6, SE.mk 0 5 6, SE.mk 1 1 8, SE.mk 1 2 2, SE.mk 1 3 2, SE.mk 1 4 16, SE.mk 1 5 8, SE.mk 2 3 2, SE.mk 2 4 6, SE.mk 2 5 4, SE.mk 3 5 10, SE.mk 4 5 20, SE.mk 5 5 8]
  | 82 => [SE.mk 0 0 24, SE.mk 0 1 12, SE.mk 0 2 6, SE.mk 0 3 6, SE.mk 0 4 12, SE.mk 0 5 12, SE.mk 1 4 12, SE.mk 1 5 12, SE.mk 4 4 12]
  | 83 => [SE.mk 0 0 12, SE.mk 0 1 18, SE.mk 0 2 6, SE.mk 1 4 24, SE.mk 1 5 12, SE.mk 3 4 6, SE.mk 4 4 12, SE.mk 4 5 12]
  | 84 => [SE.mk 0 0 12, SE.mk 0 1 6, SE.mk 0 2 18, SE.mk 1 5 12, SE.mk 3 3 12, SE.mk 3 4 6, SE.mk 4 5 12, SE.mk 5 5 48]
  | 85 => [SE.mk 0 1 10, SE.mk 0 2 2, SE.mk 1 3 4, SE.mk 1 4 8, SE.mk 1 5 20, SE.mk 2 4 12, SE.mk 3 4 2, SE.mk 3 5 8, SE.mk 4 4 8, SE.mk 4 5 12, SE.mk 5 5 16]
  | 86 => [SE.mk 1 1 12, SE.mk 1 3 6, SE.mk 1 4 24, SE.mk 1 5 12, SE.mk 2 3 6, SE.mk 2 4 6, SE.mk 4 5 24, SE.mk 5 5 12]
  | 87 => [SE.mk 0 0 8, SE.mk 0 1 10, SE.mk 0 2 4, SE.mk 0 3 4, SE.mk 0 4 10, SE.mk 0 5 12, SE.mk 1 1 4, SE.mk 1 3 4, SE.mk 1 4 12, SE.mk 1 5 12, SE.mk 2 4 4, SE.mk 4 4 12, SE.mk 4 5 4, SE.mk 5 5 4]
  | 88 => [SE.mk 0 0 8, SE.mk 0 1 8, SE.mk 0 2 6, SE.mk 0 3 4, SE.mk 0 4 4, SE.mk 0 5 18, SE.mk 1 2 2, SE.mk 1 3 2, SE.mk 1 4 4, SE.mk 1 5 8, SE.mk 2 4 2, SE.mk 2 5 4, SE.mk 3 4 6, SE.mk 3 5 2, SE.mk 4 5 8, SE.mk 5 5 16]
  | 89 => [SE.mk 0 0 8, SE.mk 0 1 12, SE.mk 0 3 2, SE.mk 0 4 8, SE.mk 0 5 18, SE.mk 1 2 4, SE.mk 1 3 6, SE.mk 1 4 16, SE.mk 1 5 4, SE.mk 2 4 2, SE.mk 2 5 2, SE.mk 4 4 8, SE.mk 4 5 8]
  | 90 => [SE.mk 0 0 40, SE.mk 0 1 14, SE.mk 0 2 4, SE.mk 0 3 4, SE.mk 0 4 22, SE.mk 0 5 12, SE.mk 1 1 8, SE.mk 1 4 4, SE.mk 1 5 4, SE.mk 4 4 4]
  | 91 => [SE.mk 0 0 24, SE.mk 0 1 12, SE.mk 0 2 2, SE.mk 0 3 8, SE.mk 0 4 16, SE.mk 0 5 22, SE.mk 1 2 4, SE.mk 1 4 4, SE.mk 1 5 4, SE.mk 2 5 2, SE.mk 4 5 4]
  | 92 => [SE.mk 0 0 16, SE.mk 0 1 12, SE.mk 0 2 4, SE.mk 0 3 2, SE.mk 0 4 6, SE.mk 0 5 20, SE.mk 1 1 4, SE.mk 1 2 4, SE.mk 1 3 2, SE.mk 1 4 4, SE.mk 1 5 4, SE.mk 2 5 2, SE.mk 3 4 4, SE.mk 3 5 2, SE.mk 4 4 8, SE.mk 4 5 8, SE.mk 5 5 4]
  | 93 => [SE.mk 0 0 20, SE.mk 0 1 10, SE.mk 0 2 10, SE.mk 0 3 4, SE.mk 0 4 4, SE.mk 0 5 12, SE.mk 1 4 4, SE.mk 1 5 16, SE.mk 3 4 6, SE.mk 4 4 12, SE.mk 4 5 4, SE.mk 5 5 8]
  | 94 => [SE.mk 0 0 68, SE.mk 0 1 16, SE.mk 0 2 2, SE.mk 0 3 2, SE.mk 0 4 24, SE.mk 0 5 8, SE.mk 1 1 8]
  | 95 => [SE.mk 0 0 24, SE.mk 0 1 24, SE.mk 0 4 8, SE.mk 0 5 16, SE.mk 1 2 6, SE.mk 1 3 2, SE.mk 1 4 4, SE.mk 3 4 4, SE.mk 4 4 12, SE.mk 4 5 8]
  | 96 => [SE.mk 0 0 28, SE.mk 0 1 16, SE.mk 0 2 6, SE.mk 0 3 2, SE.mk 0 4 8, SE.mk 0 5 12, SE.mk 1 1 12, SE.mk 1 4 4, SE.mk 1 5 4, SE.mk 3 4 4, SE.mk 4 4 16, SE.mk 4 5 4, SE.mk 5 5 4]
  | 97 => [SE.mk 0 0 16, SE.mk 0 1 8, SE.mk 0 2 14, SE.mk 0 3 2, SE.mk 0 5 8, SE.mk 1 5 16, SE.mk 3 3 4, SE.mk 3 4 8, SE.mk 4 4 8, SE.mk 4 5 8, SE.mk 5 5 24]
  | 98 => [SE.mk 0 0 8, SE.mk 0 1 16, SE.mk 0 2 2, SE.mk 0 3 2, SE.mk 0 5 20, SE.mk 1 2 8, SE.mk 2 5 4, SE.mk 3 3 4, SE.mk 3 5 8, SE.mk 4 4 8, SE.mk 4 5 16, SE.mk 5 5 8]
  | 99 => [SE.mk 0 0 4, SE.mk 0 1 8, SE.mk 0 2 2, SE.mk 0 3 2, SE.mk 0 5 8, SE.mk 1 3 8, SE.mk 1 4 16, SE.mk 1 5 16, SE.mk 2 4 8, SE.mk 4 4 16, SE.mk 4 5 8, SE.mk 5 5 8]
  | 100 => [SE.mk 0 0 4, SE.mk 0 1 8, SE.mk 0 5 12, SE.mk 1 2 2, SE.mk 1 3 10, SE.mk 1 4 20, SE.mk 1 5 8, SE.mk 2 4 4, SE.mk 2 5 4, SE.mk 4 4 8, SE.mk 4 5 16]
  | 101 => [SE.mk 0 0 48, SE.mk 0 1 12, SE.mk 0 3 6, SE.mk 0 4 18, SE.mk 0 5 24, SE.mk 1 2 6]
  | 102 => [SE.mk 0 0 48, SE.mk 0 3 12, SE.mk 0 5 48, SE.mk 2 2 12]
  | 103 => [SE.mk 0 0 24, SE.mk 0 1 12, SE.mk 0 4 12, SE.mk 0 5 24, SE.mk 1 2 6, SE.mk 1 3 6, SE.mk 1 4 12, SE.mk 4 4 12]
  | 104 => [SE.mk 0 0 24, SE.mk 0 1 12, SE.mk 0 5 36, SE.mk 1 3 6, SE.mk 2 2 12, SE.mk 3 4 6, SE.mk 4 5 12]
  | _ => [SE.mk 0 0 8, SE.mk 0 1 16, SE.mk 0 5 24, SE.mk 1 1 8, SE.mk 2 2 12, SE.mk 2 3 2, SE.mk 3 3 4, SE.mk 3 5 8, SE.mk 4 5 24]

def block_0 : LdltMatBlock 106 where
  dim  := 6
  rank := 4
  D    := fun k => match k.val with | 0 => 541468 | 1 => 4 | 2 => 4 | _ => 64
  L    := fun i => match i.val with
    | 0 => (fun k => match k.val with | 0 => (-4666) | 1 => (-55) | 2 => (-778) | _ => (-33))
    | 1 => (fun k => match k.val with | 0 => 1305 | 1 => 756 | 2 => 10000 | _ => 0)
    | 2 => (fun k => match k.val with | 0 => 7357 | 1 => 10000 | _ => 0)
    | 3 => (fun k => match k.val with | 0 => 10000 | _ => 0)
    | 4 => (fun k => match k.val with | 0 => 1207 | 1 => (-635) | 2 => (-6661) | _ => 2500)
    | _ => (fun k => match k.val with | 0 => 344 | 1 => (-2446) | 2 => 725 | _ => (-18))
  A    := fun g i j => sparseSymAt (entries_0 g) i.val j.val

set_option maxRecDepth 500000 in
set_option maxHeartbeats 8000000 in
theorem block_0_D_nonneg : ∀ k : Fin 4, 0 ≤ block_0.D k := by
  have h : allFin 4 (fun k => decide (0 ≤ block_0.D k)) = true := by decide
  intro k
  exact of_decide_eq_true ((allFin_true_iff.mp h) k)

def Qlo_0 : Fin 6 → Fin 6 → Int :=
  fun i => match i.val with
    | 0 => (fun j => match j.val with | 0 => 11788603387140 | _ => 0)
    | 1 => (fun j => match j.val with | 0 => (-3297100329160) | 1 => 922535826844 | _ => 0)
    | 2 => (fun j => match j.val with | 0 => (-18587386834616) | 1 => 5198602239180 | 2 => 29307598619132 | _ => 0)
    | 3 => (fun j => match j.val with | 0 => (-25264896880000) | 1 => 7066157400000 | 2 => 39835800760000 | 3 => 54146800000000 | _ => 0)
    | 4 => (fun j => match j.val with | 0 => (-3049457464684) | 1 => 852616837940 | 2 => 4808155751732 | 3 => 6535518760000 | 4 => 789416202916 | _ => 0)
    | _ => (fun j => match j.val with | 0 => (-869114132736) | 1 => 243097417856 | 2 => 1370253706144 | 3 => 1862649920000 | 4 => 224805861284 | _ => 64101212148)

def Qmat_0 (i j : Fin 6) : Int :=
  if j.val ≤ i.val then Qlo_0 i j else Qlo_0 j i

theorem block_0_Q_symm (i j : Fin 6) : Qmat_0 i j = Qmat_0 j i := by
  unfold Qmat_0
  by_cases h1 : j.val ≤ i.val
  · by_cases h2 : i.val ≤ j.val
    · have hij : i = j := Fin.ext (by omega)
      subst hij; simp
    · simp [h1, h2]
  · have h2 : i.val ≤ j.val := by omega
    simp [h1, h2]

def block_0_QrowOk (r : Fin 6) : Prop :=
  allFin (r.val + 1) (fun j => decide (matBlockQ block_0 r ⟨j.val, Nat.lt_of_lt_of_le j.isLt (Nat.succ_le_of_lt r.isLt)⟩ = Qlo_0 r ⟨j.val, Nat.lt_of_lt_of_le j.isLt (Nat.succ_le_of_lt r.isLt)⟩)) = true

instance block_0_QrowOk_dec (r : Fin 6) : Decidable (block_0_QrowOk r) :=
  inferInstanceAs (Decidable (_ = true))

set_option maxRecDepth 500000 in
set_option maxHeartbeats 16000000 in
theorem block_0_Qchk_0 :
    checkRange block_0_QrowOk 0 6 (by omega) = true := by
  decide

theorem block_0_Qrow_all (r : Fin 6) : block_0_QrowOk r := by
  have hrLt := r.isLt
  exact checkRange_sound block_0_QrowOk 0 6 (by omega) block_0_Qchk_0 r (by omega) (by omega)

theorem block_0_Q_eq_lo (i j : Fin 6) (hji : j.val ≤ i.val) : matBlockQ block_0 i j = Qlo_0 i j := by
  have hr := block_0_Qrow_all i
  have hj := of_decide_eq_true ((allFin_true_iff.mp hr) ⟨j.val, by omega⟩)
  have hfin : (⟨j.val, Nat.lt_of_lt_of_le (by omega : j.val < i.val + 1) (Nat.succ_le_of_lt i.isLt)⟩ : Fin 6) = j := Fin.ext rfl
  rwa [hfin] at hj

theorem block_0_Q_eq (i j : Fin 6) : matBlockQ block_0 i j = Qmat_0 i j := by
  unfold Qmat_0
  by_cases hji : j.val ≤ i.val
  · simp only [hji, ↓reduceIte]
    exact block_0_Q_eq_lo i j hji
  · simp only [hji, ↓reduceIte]
    rw [matBlockQ_symm block_0 i j]
    exact block_0_Q_eq_lo j i (by omega)

def fastTrace_0 (g : Fin 106) : Int :=
  sparseSymDot 6 Qmat_0 (entries_0 g)

theorem block_0_trace_eq (g : Fin 106) : matBlockTrace block_0 g = fastTrace_0 g := by
  unfold matBlockTrace fastTrace_0
  have hq : sumInt (fun i : Fin 6 => sumInt (fun j : Fin 6 => matBlockQ block_0 i j * sparseSymAt (entries_0 g) i.val j.val)) =
            sumInt (fun i : Fin 6 => sumInt (fun j : Fin 6 => Qmat_0 i j * sparseSymAt (entries_0 g) i.val j.val)) := by
    apply sumInt_congr; intro i
    apply sumInt_congr; intro j
    rw [block_0_Q_eq i j]
  change sumInt (fun i : Fin 6 => sumInt (fun j : Fin 6 => matBlockQ block_0 i j * sparseSymAt (entries_0 g) i.val j.val)) = _
  rw [hq]
  exact sumInt_sparseSymAt Qmat_0 block_0_Q_symm (entries_0 g)

def entries_1 : Fin 106 → List SE :=
  fun g => match g.val with
  | 1 => [SE.mk 0 0 (-36)]
  | 2 => [SE.mk 0 0 (-32), SE.mk 0 1 16]
  | 3 => [SE.mk 0 0 24]
  | 4 => [SE.mk 0 0 (-12), SE.mk 0 1 24, SE.mk 1 1 (-24)]
  | 5 => [SE.mk 0 0 4]
  | 6 => [SE.mk 1 1 (-96)]
  | 7 => [SE.mk 0 0 8, SE.mk 1 1 (-16)]
  | 8 => [SE.mk 0 0 8, SE.mk 0 1 (-12)]
  | 9 => [SE.mk 0 1 (-24)]
  | 10 => [SE.mk 0 0 12]
  | 11 => [SE.mk 0 0 12, SE.mk 0 1 (-4)]
  | 12 => [SE.mk 0 1 (-12), SE.mk 1 1 12]
  | 14 => [SE.mk 0 0 (-4), SE.mk 0 1 4]
  | 15 => [SE.mk 0 1 8, SE.mk 1 1 (-12)]
  | 16 => [SE.mk 0 0 4, SE.mk 0 1 (-4), SE.mk 1 1 4]
  | 17 => [SE.mk 0 0 8, SE.mk 0 1 (-8), SE.mk 1 1 4]
  | 18 => [SE.mk 0 1 (-4), SE.mk 1 1 4]
  | 20 => [SE.mk 0 1 (-12), SE.mk 1 1 24]
  | 21 => [SE.mk 0 0 4]
  | 22 => [SE.mk 0 1 (-4)]
  | 23 => [SE.mk 0 0 (-8), SE.mk 0 1 12, SE.mk 1 1 (-12)]
  | 24 => [SE.mk 0 0 (-8), SE.mk 0 1 8]
  | 25 => [SE.mk 0 0 (-8), SE.mk 0 1 4]
  | 26 => [SE.mk 1 1 20]
  | 27 => [SE.mk 0 0 8, SE.mk 0 1 (-16), SE.mk 1 1 4]
  | 28 => [SE.mk 0 0 8, SE.mk 0 1 (-12), SE.mk 1 1 24]
  | 29 => [SE.mk 0 0 12, SE.mk 0 1 (-8)]
  | 30 => [SE.mk 0 0 4, SE.mk 0 1 8, SE.mk 1 1 (-16)]
  | 31 => [SE.mk 0 0 8]
  | 32 => [SE.mk 0 0 (-16), SE.mk 0 1 4]
  | 33 => [SE.mk 0 1 (-8)]
  | 34 => [SE.mk 0 0 (-8), SE.mk 0 1 4]
  | 35 => [SE.mk 0 0 (-4), SE.mk 0 1 4, SE.mk 1 1 (-4)]
  | 36 => [SE.mk 0 0 (-4)]
  | 37 => [SE.mk 0 0 (-4), SE.mk 0 1 16, SE.mk 1 1 (-8)]
  | 38 => [SE.mk 0 0 8, SE.mk 0 1 4]
  | 39 => [SE.mk 0 0 8, SE.mk 0 1 (-4), SE.mk 1 1 20]
  | 40 => [SE.mk 0 1 (-12), SE.mk 1 1 12]
  | 41 => [SE.mk 0 1 (-24), SE.mk 1 1 12]
  | 42 => [SE.mk 0 0 20]
  | 43 => [SE.mk 0 1 8, SE.mk 1 1 (-16)]
  | 44 => [SE.mk 0 0 8, SE.mk 0 1 (-16), SE.mk 1 1 16]
  | 45 => [SE.mk 0 1 (-12), SE.mk 1 1 8]
  | 46 => [SE.mk 0 0 12, SE.mk 0 1 (-8), SE.mk 1 1 8]
  | 47 => [SE.mk 0 0 4, SE.mk 0 1 (-4)]
  | 48 => [SE.mk 1 1 (-16)]
  | 49 => [SE.mk 0 0 8, SE.mk 0 1 (-8), SE.mk 1 1 28]
  | 50 => [SE.mk 0 1 (-20), SE.mk 1 1 36]
  | 51 => [SE.mk 0 0 8, SE.mk 0 1 (-8), SE.mk 1 1 48]
  | 52 => [SE.mk 0 1 (-12), SE.mk 1 1 72]
  | 53 => [SE.mk 1 1 120]
  | 54 => [SE.mk 0 0 4, SE.mk 0 1 (-8), SE.mk 1 1 4]
  | 55 => [SE.mk 0 1 (-4)]
  | 56 => [SE.mk 0 1 8]
  | 57 => [SE.mk 0 0 8, SE.mk 0 1 (-12), SE.mk 1 1 8]
  | 58 => [SE.mk 0 0 8, SE.mk 0 1 (-4)]
  | 59 => [SE.mk 0 0 (-4)]
  | 60 => [SE.mk 1 1 (-4)]
  | 61 => [SE.mk 1 1 (-4)]
  | 62 => [SE.mk 0 1 8, SE.mk 1 1 (-16)]
  | 63 => [SE.mk 0 0 12]
  | 64 => [SE.mk 0 0 4, SE.mk 0 1 (-8)]
  | 65 => [SE.mk 0 1 (-12), SE.mk 1 1 8]
  | 66 => [SE.mk 0 1 (-24), SE.mk 1 1 8]
  | 67 => [SE.mk 1 1 (-8)]
  | 68 => [SE.mk 0 0 4, SE.mk 0 1 (-12), SE.mk 1 1 8]
  | 69 => [SE.mk 0 1 (-4), SE.mk 1 1 4]
  | 70 => [SE.mk 0 0 8]
  | 71 => [SE.mk 0 0 4, SE.mk 0 1 16, SE.mk 1 1 (-16)]
  | 72 => [SE.mk 0 0 8, SE.mk 0 1 (-8)]
  | 73 => [SE.mk 0 0 12, SE.mk 0 1 (-16)]
  | 74 => [SE.mk 0 1 (-4), SE.mk 1 1 8]
  | 75 => [SE.mk 1 1 24]
  | 77 => [SE.mk 0 0 (-24), SE.mk 0 1 4]
  | 78 => [SE.mk 0 0 (-16), SE.mk 0 1 16, SE.mk 1 1 (-8)]
  | 79 => [SE.mk 0 0 16, SE.mk 0 1 (-8)]
  | 80 => [SE.mk 0 0 (-16), SE.mk 0 1 20]
  | 81 => [SE.mk 0 1 (-8)]
  | 82 => [SE.mk 0 0 12]
  | 83 => [SE.mk 0 0 12, SE.mk 0 1 12]
  | 84 => [SE.mk 0 1 12, SE.mk 1 1 (-48)]
  | 85 => [SE.mk 0 0 8, SE.mk 0 1 (-4)]
  | 86 => [SE.mk 0 1 (-24), SE.mk 1 1 12]
  | 87 => [SE.mk 0 0 12, SE.mk 0 1 (-4), SE.mk 1 1 4]
  | 88 => [SE.mk 0 1 4]
  | 89 => [SE.mk 0 0 8, SE.mk 0 1 (-8)]
  | 90 => [SE.mk 0 0 4]
  | 91 => [SE.mk 0 1 (-4)]
  | 92 => [SE.mk 0 0 (-8), SE.mk 0 1 4, SE.mk 1 1 (-4)]
  | 93 => [SE.mk 0 0 (-4), SE.mk 0 1 4, SE.mk 1 1 (-8)]
  | 95 => [SE.mk 0 0 (-12), SE.mk 0 1 8]
  | 96 => [SE.mk 0 0 (-16), SE.mk 0 1 4, SE.mk 1 1 (-4)]
  | 97 => [SE.mk 0 0 (-8), SE.mk 0 1 8, SE.mk 1 1 (-24)]
  | 98 => [SE.mk 0 0 (-8), SE.mk 0 1 16, SE.mk 1 1 (-8)]
  | 99 => [SE.mk 0 0 16, SE.mk 0 1 (-8), SE.mk 1 1 8]
  | 100 => [SE.mk 0 0 8, SE.mk 0 1 (-16)]
  | 103 => [SE.mk 0 0 12]
  | 104 => [SE.mk 0 1 12]
  | 105 => [SE.mk 0 1 24]
  | _ => []

def block_1 : LdltMatBlock 106 where
  dim  := 2
  rank := 2
  D    := fun k => match k.val with | 0 => 416552 | _ => 400000000
  L    := fun i => match i.val with
    | 0 => (fun k => match k.val with | 0 => (-3917) | _ => 1)
    | _ => (fun k => match k.val with | 0 => 10000 | _ => 0)
  A    := fun g i j => sparseSymAt (entries_1 g) i.val j.val

set_option maxRecDepth 500000 in
set_option maxHeartbeats 8000000 in
theorem block_1_D_nonneg : ∀ k : Fin 2, 0 ≤ block_1.D k := by
  have h : allFin 2 (fun k => decide (0 ≤ block_1.D k)) = true := by decide
  intro k
  exact of_decide_eq_true ((allFin_true_iff.mp h) k)

def Qlo_1 : Fin 2 → Fin 2 → Int :=
  fun i => match i.val with
    | 0 => (fun j => match j.val with | 0 => 6391511098728 | _ => 0)
    | _ => (fun j => match j.val with | 0 => (-16316341840000) | _ => 41655200000000)

def Qmat_1 (i j : Fin 2) : Int :=
  if j.val ≤ i.val then Qlo_1 i j else Qlo_1 j i

theorem block_1_Q_symm (i j : Fin 2) : Qmat_1 i j = Qmat_1 j i := by
  unfold Qmat_1
  by_cases h1 : j.val ≤ i.val
  · by_cases h2 : i.val ≤ j.val
    · have hij : i = j := Fin.ext (by omega)
      subst hij; simp
    · simp [h1, h2]
  · have h2 : i.val ≤ j.val := by omega
    simp [h1, h2]

def block_1_QrowOk (r : Fin 2) : Prop :=
  allFin (r.val + 1) (fun j => decide (matBlockQ block_1 r ⟨j.val, Nat.lt_of_lt_of_le j.isLt (Nat.succ_le_of_lt r.isLt)⟩ = Qlo_1 r ⟨j.val, Nat.lt_of_lt_of_le j.isLt (Nat.succ_le_of_lt r.isLt)⟩)) = true

instance block_1_QrowOk_dec (r : Fin 2) : Decidable (block_1_QrowOk r) :=
  inferInstanceAs (Decidable (_ = true))

set_option maxRecDepth 500000 in
set_option maxHeartbeats 16000000 in
theorem block_1_Qchk_0 :
    checkRange block_1_QrowOk 0 2 (by omega) = true := by
  decide

theorem block_1_Qrow_all (r : Fin 2) : block_1_QrowOk r := by
  have hrLt := r.isLt
  exact checkRange_sound block_1_QrowOk 0 2 (by omega) block_1_Qchk_0 r (by omega) (by omega)

theorem block_1_Q_eq_lo (i j : Fin 2) (hji : j.val ≤ i.val) : matBlockQ block_1 i j = Qlo_1 i j := by
  have hr := block_1_Qrow_all i
  have hj := of_decide_eq_true ((allFin_true_iff.mp hr) ⟨j.val, by omega⟩)
  have hfin : (⟨j.val, Nat.lt_of_lt_of_le (by omega : j.val < i.val + 1) (Nat.succ_le_of_lt i.isLt)⟩ : Fin 2) = j := Fin.ext rfl
  rwa [hfin] at hj

theorem block_1_Q_eq (i j : Fin 2) : matBlockQ block_1 i j = Qmat_1 i j := by
  unfold Qmat_1
  by_cases hji : j.val ≤ i.val
  · simp only [hji, ↓reduceIte]
    exact block_1_Q_eq_lo i j hji
  · simp only [hji, ↓reduceIte]
    rw [matBlockQ_symm block_1 i j]
    exact block_1_Q_eq_lo j i (by omega)

def fastTrace_1 (g : Fin 106) : Int :=
  sparseSymDot 2 Qmat_1 (entries_1 g)

theorem block_1_trace_eq (g : Fin 106) : matBlockTrace block_1 g = fastTrace_1 g := by
  unfold matBlockTrace fastTrace_1
  have hq : sumInt (fun i : Fin 2 => sumInt (fun j : Fin 2 => matBlockQ block_1 i j * sparseSymAt (entries_1 g) i.val j.val)) =
            sumInt (fun i : Fin 2 => sumInt (fun j : Fin 2 => Qmat_1 i j * sparseSymAt (entries_1 g) i.val j.val)) := by
    apply sumInt_congr; intro i
    apply sumInt_congr; intro j
    rw [block_1_Q_eq i j]
  change sumInt (fun i : Fin 2 => sumInt (fun j : Fin 2 => matBlockQ block_1 i j * sparseSymAt (entries_1 g) i.val j.val)) = _
  rw [hq]
  exact sumInt_sparseSymAt Qmat_1 block_1_Q_symm (entries_1 g)

def entries_2 : Fin 106 → List SE :=
  fun g => match g.val with
  | 0 => [SE.mk 0 0 720]
  | 1 => [SE.mk 1 2 72, SE.mk 9 10 144]
  | 2 => [SE.mk 3 3 16, SE.mk 4 5 16, SE.mk 11 11 32, SE.mk 12 13 32, SE.mk 14 15 32, SE.mk 16 16 32]
  | 3 => [SE.mk 3 11 48, SE.mk 11 11 48]
  | 4 => [SE.mk 17 18 24, SE.mk 19 20 24, SE.mk 21 22 24]
  | 5 => [SE.mk 17 22 8, SE.mk 18 21 8, SE.mk 19 20 8]
  | 6 => [SE.mk 6 6 48, SE.mk 23 23 96]
  | 7 => [SE.mk 6 23 16, SE.mk 23 23 16]
  | 8 => [SE.mk 3 4 4, SE.mk 3 5 4, SE.mk 3 16 8, SE.mk 11 12 8, SE.mk 11 13 8, SE.mk 11 14 8, SE.mk 11 15 8]
  | 10 => [SE.mk 1 9 12, SE.mk 1 10 12, SE.mk 1 11 12, SE.mk 2 9 12, SE.mk 2 10 12, SE.mk 2 11 12, SE.mk 3 9 12, SE.mk 3 10 12, SE.mk 9 9 12, SE.mk 9 10 12, SE.mk 9 11 12, SE.mk 10 10 12, SE.mk 10 11 12]
  | 11 => [SE.mk 1 4 2, SE.mk 1 5 2, SE.mk 1 11 8, SE.mk 2 11 8, SE.mk 2 16 4, SE.mk 3 4 2, SE.mk 3 5 2, SE.mk 3 9 8, SE.mk 3 10 8, SE.mk 3 16 4, SE.mk 9 11 8, SE.mk 9 12 4, SE.mk 9 13 4, SE.mk 10 11 8, SE.mk 10 14 4, SE.mk 10 15 4, SE.mk 11 12 4, SE.mk 11 13 4, SE.mk 11 14 4, SE.mk 11 15 4]
  | 13 => [SE.mk 4 19 2, SE.mk 4 22 2, SE.mk 5 19 2, SE.mk 5 21 2, SE.mk 12 17 2, SE.mk 12 18 2, SE.mk 12 20 2, SE.mk 12 21 2, SE.mk 13 17 4, SE.mk 13 19 2, SE.mk 13 21 2, SE.mk 14 17 2, SE.mk 14 18 2, SE.mk 14 20 2, SE.mk 14 22 2, SE.mk 15 18 4, SE.mk 15 19 2, SE.mk 15 22 2, SE.mk 16 20 4, SE.mk 16 21 2, SE.mk 16 22 2]
  | 14 => [SE.mk 3 12 2, SE.mk 3 13 2, SE.mk 3 14 2, SE.mk 3 15 2, SE.mk 4 11 2, SE.mk 4 13 2, SE.mk 4 14 2, SE.mk 4 22 2, SE.mk 5 11 2, SE.mk 5 12 2, SE.mk 5 15 2, SE.mk 5 21 2, SE.mk 11 12 2, SE.mk 11 13 2, SE.mk 11 14 2, SE.mk 11 15 2, SE.mk 11 16 4, SE.mk 12 13 2, SE.mk 12 15 2, SE.mk 12 16 2, SE.mk 12 18 2, SE.mk 12 20 2, SE.mk 13 14 2, SE.mk 13 16 2, SE.mk 13 17 2, SE.mk 13 19 2, SE.mk 14 15 2, SE.mk 14 16 2, SE.mk 14 17 2, SE.mk 14 20 2, SE.mk 15 16 2, SE.mk 15 18 2, SE.mk 15 19 2, SE.mk 16 21 2, SE.mk 16 22 2]
  | 15 => [SE.mk 7 18 4, SE.mk 7 19 4, SE.mk 7 22 4, SE.mk 8 17 4, SE.mk 8 19 4, SE.mk 8 21 4, SE.mk 17 24 4, SE.mk 18 24 4, SE.mk 20 24 8, SE.mk 21 24 4, SE.mk 22 24 4]
  | 16 => [SE.mk 17 19 2, SE.mk 17 20 2, SE.mk 17 21 2, SE.mk 17 22 2, SE.mk 18 19 2, SE.mk 18 20 2, SE.mk 18 21 2, SE.mk 18 22 2, SE.mk 19 21 2, SE.mk 19 22 2, SE.mk 20 21 2, SE.mk 20 22 2]
  | 17 => [SE.mk 1 11 4, SE.mk 1 17 4, SE.mk 1 18 4, SE.mk 2 11 4, SE.mk 2 17 4, SE.mk 2 18 4, SE.mk 3 9 4, SE.mk 3 10 4, SE.mk 9 11 4, SE.mk 9 19 4, SE.mk 9 20 4, SE.mk 9 21 4, SE.mk 9 22 4, SE.mk 10 11 4, SE.mk 10 19 4, SE.mk 10 20 4, SE.mk 10 21 4, SE.mk 10 22 4]
  | 18 => [SE.mk 4 22 2, SE.mk 4 23 2, SE.mk 5 21 2, SE.mk 5 23 2, SE.mk 6 12 2, SE.mk 6 13 2, SE.mk 6 14 2, SE.mk 6 15 2, SE.mk 12 18 2, SE.mk 12 20 2, SE.mk 12 23 2, SE.mk 13 17 2, SE.mk 13 19 2, SE.mk 13 23 2, SE.mk 14 17 2, SE.mk 14 20 2, SE.mk 14 23 2, SE.mk 15 18 2, SE.mk 15 19 2, SE.mk 15 23 2, SE.mk 16 21 2, SE.mk 16 22 2, SE.mk 16 23 4]
  | 19 => [SE.mk 4 22 4, SE.mk 5 21 4, SE.mk 12 18 4, SE.mk 12 20 4, SE.mk 13 17 4, SE.mk 13 19 4, SE.mk 14 17 4, SE.mk 14 20 4, SE.mk 15 18 4, SE.mk 15 19 4, SE.mk 16 21 4, SE.mk 16 22 4]
  | 20 => [SE.mk 1 6 12, SE.mk 2 6 12, SE.mk 9 23 24, SE.mk 10 23 24]
  | 21 => [SE.mk 0 1 16, SE.mk 0 2 16, SE.mk 0 3 8, SE.mk 0 9 32, SE.mk 0 10 32, SE.mk 0 11 16, SE.mk 1 9 16, SE.mk 1 10 16, SE.mk 2 9 16, SE.mk 2 10 16, SE.mk 9 9 16, SE.mk 9 10 16, SE.mk 10 10 16]
  | 22 => [SE.mk 0 1 4, SE.mk 0 2 4, SE.mk 0 3 16, SE.mk 0 4 4, SE.mk 0 5 4, SE.mk 0 9 8, SE.mk 0 10 8, SE.mk 0 11 32, SE.mk 0 12 8, SE.mk 0 13 8, SE.mk 0 14 8, SE.mk 0 15 8, SE.mk 0 16 8, SE.mk 1 16 8, SE.mk 2 4 4, SE.mk 2 5 4, SE.mk 9 14 8, SE.mk 9 15 8, SE.mk 10 12 8, SE.mk 10 13 8]
  | 23 => [SE.mk 4 18 4, SE.mk 5 17 4, SE.mk 12 20 4, SE.mk 12 22 4, SE.mk 13 19 4, SE.mk 13 21 4, SE.mk 14 20 4, SE.mk 14 21 4, SE.mk 15 19 4, SE.mk 15 22 4, SE.mk 16 17 4, SE.mk 16 18 4, SE.mk 17 19 4, SE.mk 17 20 4, SE.mk 18 19 4, SE.mk 18 20 4, SE.mk 21 21 4, SE.mk 21 22 4, SE.mk 22 22 4]
  | 24 => [SE.mk 1 13 4, SE.mk 1 15 4, SE.mk 1 20 4, SE.mk 2 12 4, SE.mk 2 14 4, SE.mk 2 19 4, SE.mk 3 12 4, SE.mk 3 13 4, SE.mk 3 14 4, SE.mk 3 15 4, SE.mk 4 10 4, SE.mk 4 11 4, SE.mk 5 9 4, SE.mk 5 11 4, SE.mk 9 13 4, SE.mk 9 14 4, SE.mk 9 16 4, SE.mk 9 18 4, SE.mk 9 22 4, SE.mk 10 12 4, SE.mk 10 15 4, SE.mk 10 16 4, SE.mk 10 17 4, SE.mk 10 21 4, SE.mk 11 12 4, SE.mk 11 13 4, SE.mk 11 14 4, SE.mk 11 15 4, SE.mk 11 16 8]
  | 25 => [SE.mk 1 13 2, SE.mk 1 15 2, SE.mk 1 20 4, SE.mk 1 21 2, SE.mk 1 22 2, SE.mk 2 12 2, SE.mk 2 14 2, SE.mk 2 19 4, SE.mk 2 21 2, SE.mk 2 22 2, SE.mk 4 10 2, SE.mk 4 20 2, SE.mk 5 9 2, SE.mk 5 20 2, SE.mk 9 13 2, SE.mk 9 14 2, SE.mk 9 16 2, SE.mk 9 17 2, SE.mk 9 18 6, SE.mk 9 19 2, SE.mk 9 20 2, SE.mk 9 22 4, SE.mk 10 12 2, SE.mk 10 15 2, SE.mk 10 16 2, SE.mk 10 17 6, SE.mk 10 18 2, SE.mk 10 19 2, SE.mk 10 20 2, SE.mk 10 21 4, SE.mk 12 18 2, SE.mk 12 22 2, SE.mk 13 18 2, SE.mk 13 22 2, SE.mk 14 17 2, SE.mk 14 21 2, SE.mk 15 17 2, SE.mk 15 21 2, SE.mk 16 19 4]
  | 26 => [SE.mk 0 17 20, SE.mk 0 18 20, SE.mk 0 19 20, SE.mk 0 20 20, SE.mk 0 21 20, SE.mk 0 22 20]
  | 27 => [SE.mk 3 17 4, SE.mk 3 18 4, SE.mk 11 19 4, SE.mk 11 20 4, SE.mk 11 21 4, SE.mk 11 22 4]
  | 28 => [SE.mk 3 17 4, SE.mk 3 18 4, SE.mk 11 19 4, SE.mk 11 20 4, SE.mk 11 21 4, SE.mk 11 22 4]
  | 29 => [SE.mk 3 4 4, SE.mk 3 5 4, SE.mk 3 16 8, SE.mk 4 12 4, SE.mk 5 14 4, SE.mk 11 12 8, SE.mk 11 13 8, SE.mk 11 14 8, SE.mk 11 15 8, SE.mk 12 12 4, SE.mk 13 15 4, SE.mk 13 16 4, SE.mk 14 14 4, SE.mk 15 16 4]
  | 30 => [SE.mk 6 19 4, SE.mk 6 20 4, SE.mk 17 17 4, SE.mk 17 18 4, SE.mk 17 23 4, SE.mk 18 18 4, SE.mk 18 23 4, SE.mk 19 21 4, SE.mk 19 22 4, SE.mk 20 21 4, SE.mk 20 22 4, SE.mk 21 23 4, SE.mk 22 23 4]
  | 31 => [SE.mk 1 1 8, SE.mk 1 4 4, SE.mk 1 5 4, SE.mk 1 9 16, SE.mk 1 10 16, SE.mk 2 2 8, SE.mk 2 9 16, SE.mk 2 10 16, SE.mk 2 16 8, SE.mk 9 9 32, SE.mk 9 10 16, SE.mk 9 12 8, SE.mk 9 13 8, SE.mk 10 10 32, SE.mk 10 14 8, SE.mk 10 15 8]
  | 32 => [SE.mk 1 3 4, SE.mk 1 13 4, SE.mk 1 15 4, SE.mk 2 3 4, SE.mk 2 12 4, SE.mk 2 14 4, SE.mk 4 10 4, SE.mk 4 13 4, SE.mk 4 14 4, SE.mk 5 9 4, SE.mk 5 12 4, SE.mk 5 15 4, SE.mk 9 11 8, SE.mk 9 13 4, SE.mk 9 14 4, SE.mk 9 16 4, SE.mk 10 11 8, SE.mk 10 12 4, SE.mk 10 15 4, SE.mk 10 16 4, SE.mk 12 13 4, SE.mk 12 15 4, SE.mk 12 16 4, SE.mk 13 14 4, SE.mk 13 16 4, SE.mk 14 15 4, SE.mk 14 16 4, SE.mk 15 16 4]
  | 33 => [SE.mk 1 1 8, SE.mk 1 16 16, SE.mk 2 2 8, SE.mk 2 4 8, SE.mk 2 5 8, SE.mk 9 9 16, SE.mk 9 14 16, SE.mk 9 15 16, SE.mk 10 10 16, SE.mk 10 12 16, SE.mk 10 13 16]
  | 34 => [SE.mk 4 13 8, SE.mk 4 14 8, SE.mk 5 12 8, SE.mk 5 15 8, SE.mk 12 13 8, SE.mk 12 15 8, SE.mk 12 16 8, SE.mk 13 14 8, SE.mk 13 16 8, SE.mk 14 15 8, SE.mk 14 16 8, SE.mk 15 16 8]
  | 35 => [SE.mk 3 12 2, SE.mk 3 13 2, SE.mk 3 14 2, SE.mk 3 15 2, SE.mk 4 11 2, SE.mk 4 13 2, SE.mk 4 14 2, SE.mk 4 16 4, SE.mk 4 19 2, SE.mk 5 11 2, SE.mk 5 12 2, SE.mk 5 15 2, SE.mk 5 16 4, SE.mk 5 19 2, SE.mk 11 12 2, SE.mk 11 13 2, SE.mk 11 14 2, SE.mk 11 15 2, SE.mk 11 16 4, SE.mk 12 13 2, SE.mk 12 14 4, SE.mk 12 15 6, SE.mk 12 16 2, SE.mk 12 17 2, SE.mk 12 21 2, SE.mk 13 14 6, SE.mk 13 15 4, SE.mk 13 16 2, SE.mk 13 17 2, SE.mk 13 21 2, SE.mk 14 15 2, SE.mk 14 16 2, SE.mk 14 18 2, SE.mk 14 22 2, SE.mk 15 16 2, SE.mk 15 18 2, SE.mk 15 22 2, SE.mk 16 20 4]
  | 36 => [SE.mk 4 16 4, SE.mk 4 20 4, SE.mk 5 16 4, SE.mk 5 20 4, SE.mk 12 14 4, SE.mk 12 15 4, SE.mk 12 18 4, SE.mk 12 22 4, SE.mk 13 14 4, SE.mk 13 15 4, SE.mk 13 18 4, SE.mk 13 22 4, SE.mk 14 17 4, SE.mk 14 21 4, SE.mk 15 17 4, SE.mk 15 21 4, SE.mk 16 19 8]
  | 37 => [SE.mk 4 8 2, SE.mk 4 18 2, SE.mk 5 7 2, SE.mk 5 17 2, SE.mk 7 14 4, SE.mk 7 18 2, SE.mk 7 19 2, SE.mk 7 22 2, SE.mk 8 12 4, SE.mk 8 17 2, SE.mk 8 19 2, SE.mk 8 21 2, SE.mk 12 20 2, SE.mk 12 22 2, SE.mk 13 19 2, SE.mk 13 21 2, SE.mk 13 24 4, SE.mk 14 20 2, SE.mk 14 21 2, SE.mk 15 19 2, SE.mk 15 22 2, SE.mk 15 24 4, SE.mk 16 17 2, SE.mk 16 18 2, SE.mk 16 24 4, SE.mk 17 24 2, SE.mk 18 24 2, SE.mk 20 24 4, SE.mk 21 24 2, SE.mk 22 24 2]
  | 38 => [SE.mk 3 19 4, SE.mk 3 20 4, SE.mk 11 17 4, SE.mk 11 18 4, SE.mk 11 21 4, SE.mk 11 22 4, SE.mk 17 19 2, SE.mk 17 20 2, SE.mk 17 21 2, SE.mk 17 22 2, SE.mk 18 19 2, SE.mk 18 20 2, SE.mk 18 21 2, SE.mk 18 22 2, SE.mk 19 21 2, SE.mk 19 22 2, SE.mk 20 21 2, SE.mk 20 22 2]
  | 39 => [SE.mk 1 17 4, SE.mk 1 18 4, SE.mk 1 19 4, SE.mk 2 17 4, SE.mk 2 18 4, SE.mk 2 20 4, SE.mk 9 17 4, SE.mk 9 19 4, SE.mk 9 20 4, SE.mk 9 21 8, SE.mk 9 22 4, SE.mk 10 18 4, SE.mk 10 19 4, SE.mk 10 20 4, SE.mk 10 21 4, SE.mk 10 22 8]
  | 40 => [SE.mk 4 15 12, SE.mk 5 13 12, SE.mk 12 14 12, SE.mk 12 16 12, SE.mk 13 13 12, SE.mk 14 16 12, SE.mk 15 15 12]
  | 42 => [SE.mk 4 12 20, SE.mk 5 14 20, SE.mk 12 12 20, SE.mk 13 15 20, SE.mk 13 16 20, SE.mk 14 14 20, SE.mk 15 16 20]
  | 43 => [SE.mk 7 8 4, SE.mk 7 18 4, SE.mk 7 19 4, SE.mk 7 22 4, SE.mk 7 24 8, SE.mk 8 17 4, SE.mk 8 19 4, SE.mk 8 21 4, SE.mk 8 24 8, SE.mk 17 24 4, SE.mk 18 24 4, SE.mk 20 24 8, SE.mk 21 24 4, SE.mk 22 24 4, SE.mk 24 24 8]
  | 44 => [SE.mk 17 21 8, SE.mk 18 22 8, SE.mk 19 19 8, SE.mk 20 20 8]
  | 45 => [SE.mk 6 21 4, SE.mk 6 22 4, SE.mk 17 23 4, SE.mk 18 23 4, SE.mk 19 23 4, SE.mk 20 23 4]
  | 46 => [SE.mk 4 12 4, SE.mk 4 21 4, SE.mk 5 14 4, SE.mk 5 22 4, SE.mk 12 12 4, SE.mk 12 17 4, SE.mk 12 19 4, SE.mk 13 15 4, SE.mk 13 16 4, SE.mk 13 18 4, SE.mk 13 20 4, SE.mk 14 14 4, SE.mk 14 18 4, SE.mk 14 19 4, SE.mk 15 16 4, SE.mk 15 17 4, SE.mk 15 20 4, SE.mk 16 21 4, SE.mk 16 22 4]
  | 47 => [SE.mk 17 19 4, SE.mk 17 20 4, SE.mk 17 21 4, SE.mk 17 22 4, SE.mk 18 19 4, SE.mk 18 20 4, SE.mk 18 21 4, SE.mk 18 22 4, SE.mk 19 21 4, SE.mk 19 22 4, SE.mk 20 21 4, SE.mk 20 22 4]
  | 48 => [SE.mk 6 7 4, SE.mk 6 8 4, SE.mk 6 24 8, SE.mk 7 8 4, SE.mk 7 23 8, SE.mk 7 24 8, SE.mk 8 23 8, SE.mk 8 24 8, SE.mk 23 24 16, SE.mk 24 24 8]
  | 49 => [SE.mk 4 21 4, SE.mk 5 22 4, SE.mk 12 17 4, SE.mk 12 19 4, SE.mk 13 18 4, SE.mk 13 20 4, SE.mk 14 18 4, SE.mk 14 19 4, SE.mk 15 17 4, SE.mk 15 20 4, SE.mk 16 21 4, SE.mk 16 22 4]
  | 51 => [SE.mk 17 21 8, SE.mk 18 22 8, SE.mk 19 19 8, SE.mk 20 20 8]
  | 54 => [SE.mk 1 12 2, SE.mk 1 14 2, SE.mk 1 16 4, SE.mk 1 17 2, SE.mk 1 18 2, SE.mk 2 4 2, SE.mk 2 5 2, SE.mk 2 13 2, SE.mk 2 15 2, SE.mk 2 17 2, SE.mk 2 18 2, SE.mk 4 9 2, SE.mk 4 15 4, SE.mk 5 10 2, SE.mk 5 13 4, SE.mk 9 12 2, SE.mk 9 14 4, SE.mk 9 15 6, SE.mk 9 16 2, SE.mk 9 19 2, SE.mk 9 20 2, SE.mk 9 21 2, SE.mk 9 22 2, SE.mk 10 12 4, SE.mk 10 13 6, SE.mk 10 14 2, SE.mk 10 16 2, SE.mk 10 19 2, SE.mk 10 20 2, SE.mk 10 21 2, SE.mk 10 22 2, SE.mk 12 14 4, SE.mk 12 16 4, SE.mk 13 13 4, SE.mk 14 16 4, SE.mk 15 15 4]
  | 55 => [SE.mk 4 23 2, SE.mk 4 24 2, SE.mk 5 23 2, SE.mk 5 24 2, SE.mk 6 12 2, SE.mk 6 13 2, SE.mk 6 14 2, SE.mk 6 15 2, SE.mk 7 12 2, SE.mk 7 13 2, SE.mk 7 16 2, SE.mk 7 17 2, SE.mk 7 20 2, SE.mk 7 21 2, SE.mk 8 14 2, SE.mk 8 15 2, SE.mk 8 16 2, SE.mk 8 18 2, SE.mk 8 20 2, SE.mk 8 22 2, SE.mk 12 23 2, SE.mk 12 24 2, SE.mk 13 23 2, SE.mk 13 24 2, SE.mk 14 23 2, SE.mk 14 24 2, SE.mk 15 23 2, SE.mk 15 24 2, SE.mk 16 23 4, SE.mk 17 24 2, SE.mk 18 24 2, SE.mk 19 24 4, SE.mk 21 24 2, SE.mk 22 24 2]
  | 56 => [SE.mk 1 7 2, SE.mk 1 8 2, SE.mk 1 20 8, SE.mk 2 19 8, SE.mk 2 24 4, SE.mk 3 7 2, SE.mk 3 8 2, SE.mk 3 24 4, SE.mk 7 10 4, SE.mk 7 11 4, SE.mk 8 9 4, SE.mk 8 11 4, SE.mk 9 18 8, SE.mk 9 22 8, SE.mk 9 24 4, SE.mk 10 17 8, SE.mk 10 21 8, SE.mk 10 24 4, SE.mk 11 24 8]
  | 57 => [SE.mk 3 4 2, SE.mk 3 5 2, SE.mk 3 16 4, SE.mk 4 21 2, SE.mk 5 22 2, SE.mk 11 12 4, SE.mk 11 13 4, SE.mk 11 14 4, SE.mk 11 15 4, SE.mk 12 17 2, SE.mk 12 19 2, SE.mk 13 18 2, SE.mk 13 20 2, SE.mk 14 18 2, SE.mk 14 19 2, SE.mk 15 17 2, SE.mk 15 20 2, SE.mk 16 21 2, SE.mk 16 22 2]
  | 58 => [SE.mk 1 9 4, SE.mk 1 10 4, SE.mk 1 11 4, SE.mk 1 12 2, SE.mk 1 14 2, SE.mk 1 16 4, SE.mk 1 17 2, SE.mk 1 18 2, SE.mk 2 4 2, SE.mk 2 5 2, SE.mk 2 9 4, SE.mk 2 10 4, SE.mk 2 11 4, SE.mk 2 13 2, SE.mk 2 15 2, SE.mk 2 17 2, SE.mk 2 18 2, SE.mk 3 9 4, SE.mk 3 10 4, SE.mk 4 9 2, SE.mk 5 10 2, SE.mk 9 9 4, SE.mk 9 10 4, SE.mk 9 11 4, SE.mk 9 12 2, SE.mk 9 14 4, SE.mk 9 15 6, SE.mk 9 16 2, SE.mk 9 19 2, SE.mk 9 20 2, SE.mk 9 21 2, SE.mk 9 22 2, SE.mk 10 10 4, SE.mk 10 11 4, SE.mk 10 12 4, SE.mk 10 13 6, SE.mk 10 14 2, SE.mk 10 16 2, SE.mk 10 19 2, SE.mk 10 20 2, SE.mk 10 21 2, SE.mk 10 22 2]
  | 59 => [SE.mk 4 13 2, SE.mk 4 14 2, SE.mk 4 20 2, SE.mk 4 22 2, SE.mk 5 12 2, SE.mk 5 15 2, SE.mk 5 20 2, SE.mk 5 21 2, SE.mk 12 13 2, SE.mk 12 15 2, SE.mk 12 16 2, SE.mk 12 18 4, SE.mk 12 20 2, SE.mk 12 22 2, SE.mk 13 14 2, SE.mk 13 16 2, SE.mk 13 17 2, SE.mk 13 18 2, SE.mk 13 19 2, SE.mk 13 22 2, SE.mk 14 15 2, SE.mk 14 16 2, SE.mk 14 17 4, SE.mk 14 20 2, SE.mk 14 21 2, SE.mk 15 16 2, SE.mk 15 17 2, SE.mk 15 18 2, SE.mk 15 19 2, SE.mk 15 21 2, SE.mk 16 19 4, SE.mk 16 21 2, SE.mk 16 22 2]
  | 60 => [SE.mk 4 13 2, SE.mk 4 14 2, SE.mk 4 17 2, SE.mk 4 23 2, SE.mk 5 12 2, SE.mk 5 15 2, SE.mk 5 18 2, SE.mk 5 23 2, SE.mk 6 12 2, SE.mk 6 13 2, SE.mk 6 14 2, SE.mk 6 15 2, SE.mk 12 13 2, SE.mk 12 15 2, SE.mk 12 16 2, SE.mk 12 19 2, SE.mk 12 21 2, SE.mk 12 23 2, SE.mk 13 14 2, SE.mk 13 16 2, SE.mk 13 20 2, SE.mk 13 22 2, SE.mk 13 23 2, SE.mk 14 15 2, SE.mk 14 16 2, SE.mk 14 19 2, SE.mk 14 22 2, SE.mk 14 23 2, SE.mk 15 16 2, SE.mk 15 20 2, SE.mk 15 21 2, SE.mk 15 23 2, SE.mk 16 17 2, SE.mk 16 18 2, SE.mk 16 23 4]
  | 61 => [SE.mk 3 7 2, SE.mk 3 8 2, SE.mk 3 24 4, SE.mk 4 22 2, SE.mk 4 24 2, SE.mk 5 21 2, SE.mk 5 24 2, SE.mk 7 11 4, SE.mk 7 12 2, SE.mk 7 13 2, SE.mk 7 16 2, SE.mk 8 11 4, SE.mk 8 14 2, SE.mk 8 15 2, SE.mk 8 16 2, SE.mk 11 24 8, SE.mk 12 18 2, SE.mk 12 20 2, SE.mk 12 24 2, SE.mk 13 17 2, SE.mk 13 19 2, SE.mk 13 24 2, SE.mk 14 17 2, SE.mk 14 20 2, SE.mk 14 24 2, SE.mk 15 18 2, SE.mk 15 19 2, SE.mk 15 24 2, SE.mk 16 21 2, SE.mk 16 22 2]
  | 62 => [SE.mk 4 6 2, SE.mk 4 8 2, SE.mk 5 6 2, SE.mk 5 7 2, SE.mk 6 7 2, SE.mk 6 8 2, SE.mk 6 16 4, SE.mk 6 24 4, SE.mk 7 14 4, SE.mk 7 23 4, SE.mk 8 12 4, SE.mk 8 23 4, SE.mk 12 23 4, SE.mk 13 23 4, SE.mk 13 24 4, SE.mk 14 23 4, SE.mk 15 23 4, SE.mk 15 24 4, SE.mk 16 24 4, SE.mk 23 24 8]
  | 63 => [SE.mk 1 4 4, SE.mk 1 5 4, SE.mk 1 9 4, SE.mk 1 10 4, SE.mk 1 12 4, SE.mk 1 14 4, SE.mk 2 9 4, SE.mk 2 10 4, SE.mk 2 13 4, SE.mk 2 15 4, SE.mk 2 16 8, SE.mk 4 9 4, SE.mk 4 12 4, SE.mk 5 10 4, SE.mk 5 14 4, SE.mk 9 9 4, SE.mk 9 10 4, SE.mk 9 12 12, SE.mk 9 13 8, SE.mk 9 15 4, SE.mk 9 16 4, SE.mk 10 10 4, SE.mk 10 13 4, SE.mk 10 14 12, SE.mk 10 15 8, SE.mk 10 16 4, SE.mk 12 12 4, SE.mk 13 15 4, SE.mk 13 16 4, SE.mk 14 14 4, SE.mk 15 16 4]
  | 64 => [SE.mk 1 9 4, SE.mk 1 10 4, SE.mk 1 17 4, SE.mk 1 18 4, SE.mk 1 24 8, SE.mk 2 7 4, SE.mk 2 8 4, SE.mk 2 9 4, SE.mk 2 10 4, SE.mk 2 17 4, SE.mk 2 18 4, SE.mk 7 9 8, SE.mk 8 10 8, SE.mk 9 9 4, SE.mk 9 10 4, SE.mk 9 19 4, SE.mk 9 20 4, SE.mk 9 21 4, SE.mk 9 22 4, SE.mk 9 24 8, SE.mk 10 10 4, SE.mk 10 19 4, SE.mk 10 20 4, SE.mk 10 21 4, SE.mk 10 22 4, SE.mk 10 24 8]
  | 65 => [SE.mk 1 6 4, SE.mk 1 16 4, SE.mk 1 24 4, SE.mk 2 4 2, SE.mk 2 5 2, SE.mk 2 6 4, SE.mk 2 7 2, SE.mk 2 8 2, SE.mk 4 7 2, SE.mk 5 8 2, SE.mk 7 9 4, SE.mk 7 15 4, SE.mk 8 10 4, SE.mk 8 13 4, SE.mk 9 14 4, SE.mk 9 15 4, SE.mk 9 23 8, SE.mk 9 24 4, SE.mk 10 12 4, SE.mk 10 13 4, SE.mk 10 23 8, SE.mk 10 24 4, SE.mk 12 24 4, SE.mk 14 24 4, SE.mk 16 24 4]
  | 66 => [SE.mk 3 6 8, SE.mk 11 23 16]
  | 67 => [SE.mk 4 19 4, SE.mk 4 24 4, SE.mk 5 19 4, SE.mk 5 24 4, SE.mk 7 12 4, SE.mk 7 13 4, SE.mk 7 16 4, SE.mk 8 14 4, SE.mk 8 15 4, SE.mk 8 16 4, SE.mk 12 17 4, SE.mk 12 21 4, SE.mk 12 24 4, SE.mk 13 17 4, SE.mk 13 21 4, SE.mk 13 24 4, SE.mk 14 18 4, SE.mk 14 22 4, SE.mk 14 24 4, SE.mk 15 18 4, SE.mk 15 22 4, SE.mk 15 24 4, SE.mk 16 20 8]
  | 68 => [SE.mk 1 6 4, SE.mk 1 17 4, SE.mk 1 18 4, SE.mk 2 6 4, SE.mk 2 17 4, SE.mk 2 18 4, SE.mk 9 19 4, SE.mk 9 20 4, SE.mk 9 21 4, SE.mk 9 22 4, SE.mk 9 23 8, SE.mk 10 19 4, SE.mk 10 20 4, SE.mk 10 21 4, SE.mk 10 22 4, SE.mk 10 23 8]
  | 69 => [SE.mk 0 3 8, SE.mk 0 4 4, SE.mk 0 5 4, SE.mk 0 11 16, SE.mk 0 12 8, SE.mk 0 13 8, SE.mk 0 14 8, SE.mk 0 15 8, SE.mk 0 16 8, SE.mk 0 17 8, SE.mk 0 18 8, SE.mk 0 19 8, SE.mk 0 20 8, SE.mk 0 21 8, SE.mk 0 22 8, SE.mk 4 15 4, SE.mk 5 13 4, SE.mk 12 14 4, SE.mk 12 16 4, SE.mk 13 13 4, SE.mk 14 16 4, SE.mk 15 15 4]
  | 70 => [SE.mk 0 4 8, SE.mk 0 5 8, SE.mk 0 6 8, SE.mk 0 12 16, SE.mk 0 13 16, SE.mk 0 14 16, SE.mk 0 15 16, SE.mk 0 16 16, SE.mk 0 23 16, SE.mk 4 4 8, SE.mk 5 5 8, SE.mk 12 12 16, SE.mk 13 13 16, SE.mk 14 14 16, SE.mk 15 15 16, SE.mk 16 16 16]
  | 71 => [SE.mk 3 23 8, SE.mk 6 11 8, SE.mk 11 23 8, SE.mk 17 17 8, SE.mk 17 18 8, SE.mk 18 18 8, SE.mk 19 21 8, SE.mk 19 22 8, SE.mk 20 21 8, SE.mk 20 22 8]
  | 72 => [SE.mk 1 6 4, SE.mk 1 16 8, SE.mk 2 4 4, SE.mk 2 5 4, SE.mk 2 6 4, SE.mk 4 4 4, SE.mk 5 5 4, SE.mk 9 14 8, SE.mk 9 15 8, SE.mk 9 23 8, SE.mk 10 12 8, SE.mk 10 13 8, SE.mk 10 23 8, SE.mk 12 12 8, SE.mk 13 13 8, SE.mk 14 14 8, SE.mk 15 15 8, SE.mk 16 16 8]
  | 73 => [SE.mk 3 6 8, SE.mk 11 23 16]
  | 74 => [SE.mk 0 4 2, SE.mk 0 5 2, SE.mk 0 6 8, SE.mk 0 7 6, SE.mk 0 8 6, SE.mk 0 12 4, SE.mk 0 13 4, SE.mk 0 14 4, SE.mk 0 15 4, SE.mk 0 16 4, SE.mk 0 17 8, SE.mk 0 18 8, SE.mk 0 19 8, SE.mk 0 20 8, SE.mk 0 21 8, SE.mk 0 22 8, SE.mk 0 23 16, SE.mk 0 24 12, SE.mk 4 7 2, SE.mk 5 8 2, SE.mk 7 15 4, SE.mk 8 13 4, SE.mk 12 24 4, SE.mk 14 24 4, SE.mk 16 24 4]
  | 75 => [SE.mk 0 6 24, SE.mk 0 7 12, SE.mk 0 8 12, SE.mk 0 23 48, SE.mk 0 24 24, SE.mk 7 7 12, SE.mk 8 8 12, SE.mk 24 24 24]
  | 76 => [SE.mk 0 0 144, SE.mk 0 1 36, SE.mk 0 2 36, SE.mk 0 9 72, SE.mk 0 10 72]
  | 77 => [SE.mk 1 2 16, SE.mk 1 3 4, SE.mk 1 13 8, SE.mk 1 15 8, SE.mk 2 3 4, SE.mk 2 12 8, SE.mk 2 14 8, SE.mk 4 10 8, SE.mk 5 9 8, SE.mk 9 10 32, SE.mk 9 11 8, SE.mk 9 13 8, SE.mk 9 14 8, SE.mk 9 16 8, SE.mk 10 11 8, SE.mk 10 12 8, SE.mk 10 15 8, SE.mk 10 16 8]
  | 78 => [SE.mk 3 21 4, SE.mk 3 22 4, SE.mk 4 5 4, SE.mk 4 18 4, SE.mk 5 17 4, SE.mk 11 17 4, SE.mk 11 18 4, SE.mk 11 19 4, SE.mk 11 20 4, SE.mk 12 13 8, SE.mk 12 20 4, SE.mk 12 22 4, SE.mk 13 19 4, SE.mk 13 21 4, SE.mk 14 15 8, SE.mk 14 20 4, SE.mk 14 21 4, SE.mk 15 19 4, SE.mk 15 22 4, SE.mk 16 16 8, SE.mk 16 17 4, SE.mk 16 18 4]
  | 79 => [SE.mk 3 11 16, SE.mk 3 17 4, SE.mk 3 18 4, SE.mk 11 11 16, SE.mk 11 19 4, SE.mk 11 20 4, SE.mk 11 21 4, SE.mk 11 22 4]
  | 80 => [SE.mk 4 5 8, SE.mk 4 8 4, SE.mk 5 7 4, SE.mk 7 14 8, SE.mk 8 12 8, SE.mk 12 13 16, SE.mk 13 24 8, SE.mk 14 15 16, SE.mk 15 24 8, SE.mk 16 16 16, SE.mk 16 24 8]
  | 81 => [SE.mk 17 22 8, SE.mk 18 21 8, SE.mk 19 20 8]
  | 82 => [SE.mk 1 9 12, SE.mk 1 10 12, SE.mk 1 19 12, SE.mk 2 9 12, SE.mk 2 10 12, SE.mk 2 20 12, SE.mk 9 9 12, SE.mk 9 10 12, SE.mk 9 17 12, SE.mk 9 21 12, SE.mk 10 10 12, SE.mk 10 18 12, SE.mk 10 22 12]
  | 83 => [SE.mk 3 19 12, SE.mk 3 20 12, SE.mk 11 17 12, SE.mk 11 18 12, SE.mk 11 21 12, SE.mk 11 22 12]
  | 84 => [SE.mk 6 17 12, SE.mk 6 18 12, SE.mk 19 23 12, SE.mk 20 23 12, SE.mk 21 23 12, SE.mk 22 23 12]
  | 85 => [SE.mk 6 21 4, SE.mk 6 22 4, SE.mk 17 23 4, SE.mk 18 23 4, SE.mk 19 23 4, SE.mk 20 23 4]
  | 87 => [SE.mk 1 4 2, SE.mk 1 5 2, SE.mk 1 11 4, SE.mk 1 19 4, SE.mk 2 11 4, SE.mk 2 16 4, SE.mk 2 20 4, SE.mk 3 9 4, SE.mk 3 10 4, SE.mk 4 21 2, SE.mk 5 22 2, SE.mk 9 11 4, SE.mk 9 12 4, SE.mk 9 13 4, SE.mk 9 17 4, SE.mk 9 21 4, SE.mk 10 11 4, SE.mk 10 14 4, SE.mk 10 15 4, SE.mk 10 18 4, SE.mk 10 22 4, SE.mk 12 17 2, SE.mk 12 19 2, SE.mk 13 18 2, SE.mk 13 20 2, SE.mk 14 18 2, SE.mk 14 19 2, SE.mk 15 17 2, SE.mk 15 20 2, SE.mk 16 21 2, SE.mk 16 22 2]
  | 88 => [SE.mk 1 7 2, SE.mk 1 8 2, SE.mk 1 20 4, SE.mk 1 23 4, SE.mk 2 19 4, SE.mk 2 23 4, SE.mk 2 24 4, SE.mk 6 9 4, SE.mk 6 10 4, SE.mk 7 10 4, SE.mk 7 17 2, SE.mk 7 20 2, SE.mk 7 21 2, SE.mk 8 9 4, SE.mk 8 18 2, SE.mk 8 20 2, SE.mk 8 22 2, SE.mk 9 18 4, SE.mk 9 22 4, SE.mk 9 23 4, SE.mk 9 24 4, SE.mk 10 17 4, SE.mk 10 21 4, SE.mk 10 23 4, SE.mk 10 24 4, SE.mk 17 24 2, SE.mk 18 24 2, SE.mk 19 24 4, SE.mk 21 24 2, SE.mk 22 24 2]
  | 89 => [SE.mk 1 4 2, SE.mk 1 5 2, SE.mk 1 17 4, SE.mk 1 18 4, SE.mk 2 16 4, SE.mk 2 17 4, SE.mk 2 18 4, SE.mk 3 4 2, SE.mk 3 5 2, SE.mk 3 16 4, SE.mk 9 12 4, SE.mk 9 13 4, SE.mk 9 19 4, SE.mk 9 20 4, SE.mk 9 21 4, SE.mk 9 22 4, SE.mk 10 14 4, SE.mk 10 15 4, SE.mk 10 19 4, SE.mk 10 20 4, SE.mk 10 21 4, SE.mk 10 22 4, SE.mk 11 12 4, SE.mk 11 13 4, SE.mk 11 14 4, SE.mk 11 15 4]
  | 90 => [SE.mk 0 1 8, SE.mk 0 2 8, SE.mk 0 4 4, SE.mk 0 5 4, SE.mk 0 9 16, SE.mk 0 10 16, SE.mk 0 12 8, SE.mk 0 13 8, SE.mk 0 14 8, SE.mk 0 15 8, SE.mk 0 16 8, SE.mk 0 17 4, SE.mk 0 18 4, SE.mk 0 19 4, SE.mk 0 20 4, SE.mk 0 21 4, SE.mk 0 22 4, SE.mk 1 9 4, SE.mk 1 10 4, SE.mk 1 12 4, SE.mk 1 14 4, SE.mk 2 9 4, SE.mk 2 10 4, SE.mk 2 13 4, SE.mk 2 15 4, SE.mk 4 9 4, SE.mk 5 10 4, SE.mk 9 9 4, SE.mk 9 10 4, SE.mk 9 12 4, SE.mk 9 15 4, SE.mk 9 16 4, SE.mk 10 10 4, SE.mk 10 13 4, SE.mk 10 14 4, SE.mk 10 16 4]
  | 91 => [SE.mk 0 1 4, SE.mk 0 2 4, SE.mk 0 4 2, SE.mk 0 5 2, SE.mk 0 7 6, SE.mk 0 8 6, SE.mk 0 9 8, SE.mk 0 10 8, SE.mk 0 12 4, SE.mk 0 13 4, SE.mk 0 14 4, SE.mk 0 15 4, SE.mk 0 16 4, SE.mk 0 17 8, SE.mk 0 18 8, SE.mk 0 19 8, SE.mk 0 20 8, SE.mk 0 21 8, SE.mk 0 22 8, SE.mk 0 24 12, SE.mk 1 16 4, SE.mk 1 24 4, SE.mk 2 4 2, SE.mk 2 5 2, SE.mk 2 7 2, SE.mk 2 8 2, SE.mk 7 9 4, SE.mk 8 10 4, SE.mk 9 14 4, SE.mk 9 15 4, SE.mk 9 24 4, SE.mk 10 12 4, SE.mk 10 13 4, SE.mk 10 24 4]
  | 92 => [SE.mk 1 7 2, SE.mk 1 8 2, SE.mk 1 13 2, SE.mk 1 15 2, SE.mk 1 21 2, SE.mk 1 22 2, SE.mk 2 12 2, SE.mk 2 14 2, SE.mk 2 21 2, SE.mk 2 22 2, SE.mk 2 24 4, SE.mk 4 10 2, SE.mk 4 13 2, SE.mk 4 14 2, SE.mk 4 24 2, SE.mk 5 9 2, SE.mk 5 12 2, SE.mk 5 15 2, SE.mk 5 24 2, SE.mk 7 10 4, SE.mk 7 12 2, SE.mk 7 13 2, SE.mk 7 16 2, SE.mk 8 9 4, SE.mk 8 14 2, SE.mk 8 15 2, SE.mk 8 16 2, SE.mk 9 13 2, SE.mk 9 14 2, SE.mk 9 16 2, SE.mk 9 17 2, SE.mk 9 18 2, SE.mk 9 19 2, SE.mk 9 20 2, SE.mk 9 24 4, SE.mk 10 12 2, SE.mk 10 15 2, SE.mk 10 16 2, SE.mk 10 17 2, SE.mk 10 18 2, SE.mk 10 19 2, SE.mk 10 20 2, SE.mk 10 24 4, SE.mk 12 13 2, SE.mk 12 15 2, SE.mk 12 16 2, SE.mk 12 24 2, SE.mk 13 14 2, SE.mk 13 16 2, SE.mk 13 24 2, SE.mk 14 15 2, SE.mk 14 16 2, SE.mk 14 24 2, SE.mk 15 16 2, SE.mk 15 24 2]
  | 93 => [SE.mk 1 13 4, SE.mk 1 15 4, SE.mk 1 23 4, SE.mk 2 12 4, SE.mk 2 14 4, SE.mk 2 23 4, SE.mk 4 10 4, SE.mk 4 17 4, SE.mk 5 9 4, SE.mk 5 18 4, SE.mk 6 9 4, SE.mk 6 10 4, SE.mk 9 13 4, SE.mk 9 14 4, SE.mk 9 16 4, SE.mk 9 23 4, SE.mk 10 12 4, SE.mk 10 15 4, SE.mk 10 16 4, SE.mk 10 23 4, SE.mk 12 19 4, SE.mk 12 21 4, SE.mk 13 20 4, SE.mk 13 22 4, SE.mk 14 19 4, SE.mk 14 22 4, SE.mk 15 20 4, SE.mk 15 21 4, SE.mk 16 17 4, SE.mk 16 18 4]
  | 94 => [SE.mk 0 0 48, SE.mk 0 1 16, SE.mk 0 2 16, SE.mk 0 4 8, SE.mk 0 5 8, SE.mk 0 9 32, SE.mk 0 10 32, SE.mk 0 12 16, SE.mk 0 13 16, SE.mk 0 14 16, SE.mk 0 15 16, SE.mk 0 16 16, SE.mk 1 1 8, SE.mk 2 2 8, SE.mk 9 9 16, SE.mk 10 10 16]
  | 95 => [SE.mk 1 7 4, SE.mk 1 8 4, SE.mk 1 13 8, SE.mk 1 15 8, SE.mk 2 12 8, SE.mk 2 14 8, SE.mk 2 24 8, SE.mk 4 10 8, SE.mk 5 9 8, SE.mk 7 10 8, SE.mk 8 9 8, SE.mk 9 13 8, SE.mk 9 14 8, SE.mk 9 16 8, SE.mk 9 24 8, SE.mk 10 12 8, SE.mk 10 15 8, SE.mk 10 16 8, SE.mk 10 24 8]
  | 96 => [SE.mk 1 2 8, SE.mk 1 13 4, SE.mk 1 15 4, SE.mk 1 21 4, SE.mk 1 22 4, SE.mk 2 12 4, SE.mk 2 14 4, SE.mk 2 21 4, SE.mk 2 22 4, SE.mk 4 10 4, SE.mk 4 16 4, SE.mk 5 9 4, SE.mk 5 16 4, SE.mk 9 10 16, SE.mk 9 13 4, SE.mk 9 14 4, SE.mk 9 16 4, SE.mk 9 17 4, SE.mk 9 18 4, SE.mk 9 19 4, SE.mk 9 20 4, SE.mk 10 12 4, SE.mk 10 15 4, SE.mk 10 16 4, SE.mk 10 17 4, SE.mk 10 18 4, SE.mk 10 19 4, SE.mk 10 20 4, SE.mk 12 14 4, SE.mk 12 15 4, SE.mk 13 14 4, SE.mk 13 15 4]
  | 97 => [SE.mk 4 5 4, SE.mk 4 6 4, SE.mk 5 6 4, SE.mk 6 16 8, SE.mk 12 13 8, SE.mk 12 23 8, SE.mk 13 23 8, SE.mk 14 15 8, SE.mk 14 23 8, SE.mk 15 23 8, SE.mk 16 16 8, SE.mk 17 17 8, SE.mk 18 18 8, SE.mk 19 19 8, SE.mk 20 20 8, SE.mk 21 21 8, SE.mk 22 22 8]
  | 98 => [SE.mk 4 5 4, SE.mk 4 8 4, SE.mk 5 7 4, SE.mk 7 8 4, SE.mk 7 14 8, SE.mk 7 24 8, SE.mk 8 12 8, SE.mk 8 24 8, SE.mk 12 13 8, SE.mk 13 24 8, SE.mk 14 15 8, SE.mk 15 24 8, SE.mk 16 16 8, SE.mk 16 24 8, SE.mk 24 24 8]
  | 99 => [SE.mk 3 11 16, SE.mk 11 11 16, SE.mk 17 21 8, SE.mk 18 22 8, SE.mk 19 19 8, SE.mk 20 20 8]
  | 100 => [SE.mk 3 17 8, SE.mk 3 18 8, SE.mk 11 19 8, SE.mk 11 20 8, SE.mk 11 21 8, SE.mk 11 22 8]
  | 101 => [SE.mk 0 0 48, SE.mk 0 4 12, SE.mk 0 5 12, SE.mk 0 7 12, SE.mk 0 8 12, SE.mk 0 12 24, SE.mk 0 13 24, SE.mk 0 14 24, SE.mk 0 15 24, SE.mk 0 16 24, SE.mk 0 24 24]
  | 102 => [SE.mk 0 0 48, SE.mk 0 7 48, SE.mk 0 8 48, SE.mk 0 24 96]
  | 103 => [SE.mk 1 4 12, SE.mk 1 5 12, SE.mk 2 16 24, SE.mk 9 12 24, SE.mk 9 13 24, SE.mk 10 14 24, SE.mk 10 15 24]
  | 104 => [SE.mk 1 7 12, SE.mk 1 8 12, SE.mk 2 24 24, SE.mk 7 10 24, SE.mk 8 9 24, SE.mk 9 24 24, SE.mk 10 24 24]
  | 105 => [SE.mk 4 8 8, SE.mk 5 7 8, SE.mk 7 14 16, SE.mk 8 12 16, SE.mk 13 24 16, SE.mk 15 24 16, SE.mk 16 24 16]
  | _ => []

def block_2 : LdltMatBlock 106 where
  dim  := 25
  rank := 19
  D    := fun k => match k.val with | 0 => 337496 | 1 => 189420 | 2 => 124293 | 3 => 100105 | 4 => 28803 | 5 => 1 | 6 => 1 | 7 => 1 | 8 => 1 | 9 => 1 | 10 => 1 | 11 => 1 | 12 => 1 | 13 => 1 | 14 => 1 | 15 => 1 | 16 => 1 | 17 => 1 | _ => 1
  L    := fun i => match i.val with
    | 0 => (fun k => match k.val with | 0 => 228 | 1 => 266 | 5 => (-52) | 6 => 209 | 7 => (-41) | 8 => (-185) | 9 => (-10) | 10 => (-21) | 11 => (-14) | 12 => (-12) | 13 => 1 | 14 => (-108) | 15 => 61 | 16 => (-127) | 17 => (-120) | 18 => (-17) | _ => 0)
    | 1 => (fun k => match k.val with | 0 => 5779 | 1 => 2244 | 2 => 10000 | _ => 0)
    | 2 => (fun k => match k.val with | 0 => 5861 | 1 => 2361 | 2 => (-10000) | 5 => (-9135) | 6 => 2540 | 7 => (-4561) | 8 => (-7010) | 9 => (-2261) | 10 => 467 | 11 => 262 | 12 => (-598) | 13 => (-185) | 14 => 82 | 15 => 10000 | _ => 0)
    | 3 => (fun k => match k.val with | 0 => 10000 | _ => 0)
    | 4 => (fun k => match k.val with | 0 => (-5244) | 1 => (-446) | 2 => (-1144) | 3 => 10000 | _ => 0)
    | 5 => (fun k => match k.val with | 0 => (-5244) | 1 => (-446) | 2 => (-1144) | 3 => (-10000) | 5 => 10000 | _ => 0)
    | 6 => (fun k => match k.val with | 0 => (-5842) | 1 => (-6090) | 5 => 1859 | 6 => (-4795) | 7 => 1563 | 8 => 4704 | 9 => 503 | 10 => 575 | 11 => 491 | 12 => 479 | 13 => 207 | 14 => 1825 | 15 => (-3087) | 16 => 1455 | 17 => 1150 | 18 => (-2845) | _ => 0)
    | 7 => (fun k => match k.val with | 0 => 2250 | 1 => 2626 | 2 => (-731) | 3 => 916 | 4 => 1289 | 5 => (-683) | 6 => 2889 | 7 => (-650) | 8 => (-1675) | 9 => (-253) | 10 => (-147) | 11 => (-140) | 12 => (-161) | 13 => (-76) | 14 => (-509) | 15 => 1345 | 16 => (-550) | 17 => (-269) | _ => 867)
    | 8 => (fun k => match k.val with | 0 => 2250 | 1 => 2626 | 2 => (-731) | 3 => (-916) | 4 => (-1289) | 5 => (-1013) | 6 => 1511 | 7 => (-825) | 8 => (-2707) | 9 => (-209) | 10 => (-399) | 11 => (-342) | 12 => (-287) | 13 => (-149) | 14 => (-1057) | 15 => 1501 | 16 => (-698) | 17 => (-499) | _ => 2178)
    | 9 => (fun k => match k.val with | 0 => 3346 | 1 => 6150 | 3 => 6268 | 4 => 8816 | 5 => 1981 | 6 => 10000 | _ => 0)
    | 10 => (fun k => match k.val with | 0 => 3346 | 1 => 6150 | 3 => (-6268) | 4 => (-8816) | 5 => (-273) | 6 => 480 | 7 => (-1001) | 8 => (-7153) | 9 => 235 | 10 => (-1895) | 11 => (-1580) | 12 => (-923) | 13 => (-555) | 14 => (-4288) | 15 => 1578 | 16 => (-2636) | 17 => (-1755) | 18 => 10000 | _ => 0)
    | 11 => (fun k => match k.val with | 0 => 3569 | 1 => 10000 | _ => 0)
    | 12 => (fun k => match k.val with | 0 => (-2144) | 1 => (-5343) | 2 => 5099 | 3 => 676 | 4 => 7983 | 5 => 4145 | 6 => (-939) | 7 => 3395 | 8 => 10000 | _ => 0)
    | 13 => (fun k => match k.val with | 0 => (-2102) | 1 => (-5284) | 2 => (-5099) | 3 => (-2110) | 4 => (-10000) | 5 => (-7557) | 6 => (-8762) | 7 => (-3612) | 8 => (-3250) | 9 => (-850) | 10 => 1971 | 11 => 771 | 12 => 205 | 13 => (-524) | 14 => 10000 | _ => 0)
    | 14 => (fun k => match k.val with | 0 => (-2144) | 1 => (-5343) | 2 => 5099 | 3 => (-676) | 4 => (-7983) | 5 => (-2896) | 6 => (-8621) | 7 => 780 | 8 => 4796 | 9 => 517 | 10 => 67 | 11 => 266 | 12 => (-287) | 13 => (-42) | 14 => 1870 | 15 => (-2612) | 16 => 10000 | _ => 0)
    | 15 => (fun k => match k.val with | 0 => (-2102) | 1 => (-5284) | 2 => (-5099) | 3 => 2110 | 4 => 10000 | _ => 0)
    | 16 => (fun k => match k.val with | 0 => (-5254) | 1 => (-459) | 2 => 1144 | 5 => 5718 | 6 => 452 | 7 => 2455 | 8 => 4392 | 9 => 673 | 10 => (-1000) | 11 => (-597) | 12 => 400 | 13 => (-253) | 14 => (-2542) | 15 => (-3247) | 16 => 600 | 17 => 10000 | _ => 0)
    | 17 => (fun k => match k.val with | 0 => (-4471) | 1 => 2725 | 3 => (-221) | 4 => 5206 | 5 => 8724 | 6 => 5298 | 7 => 10000 | _ => 0)
    | 18 => (fun k => match k.val with | 0 => (-4471) | 1 => 2725 | 3 => 221 | 4 => (-5206) | 5 => 3470 | 6 => 451 | 7 => 1606 | 8 => (-243) | 9 => 10000 | _ => 0)
    | 19 => (fun k => match k.val with | 0 => (-929) | 1 => (-2805) | 2 => 1904 | 5 => 62 | 6 => (-2361) | 7 => 94 | 8 => 2901 | 9 => (-763) | 10 => 622 | 11 => 778 | 12 => (-110) | 13 => 10000 | _ => 0)
    | 20 => (fun k => match k.val with | 0 => (-914) | 1 => (-2783) | 2 => (-1904) | 5 => (-1675) | 6 => (-2070) | 7 => (-827) | 8 => (-26) | 9 => (-730) | 10 => 705 | 11 => 642 | 12 => 10000 | _ => 0)
    | 21 => (fun k => match k.val with | 0 => 734 | 1 => (-5368) | 3 => 2609 | 4 => (-1848) | 5 => (-6534) | 6 => (-5517) | 7 => (-1154) | 8 => 1362 | 9 => (-794) | 10 => 10000 | _ => 0)
    | 22 => (fun k => match k.val with | 0 => 734 | 1 => (-5368) | 3 => (-2609) | 4 => 1848 | 5 => (-2139) | 6 => (-3914) | 7 => (-380) | 8 => 1677 | 9 => (-764) | 10 => 121 | 11 => 10000 | _ => 0)
    | 23 => (fun k => match k.val with | 0 => (-5441) | 1 => (-6713) | 5 => 982 | 6 => (-5439) | 7 => 1275 | 8 => 4713 | 9 => 301 | 10 => 766 | 11 => 640 | 12 => 504 | 13 => 236 | 14 => 2177 | 15 => (-2392) | 16 => 1667 | 17 => 1306 | 18 => (-3678) | _ => 0)
    | _ => (fun k => match k.val with | 0 => 2244 | 1 => 2618 | 2 => 731 | 5 => (-181) | 6 => 2022 | 7 => (-399) | 8 => (-1623) | 9 => (-78) | 10 => (-310) | 11 => (-256) | 12 => (-195) | 13 => (-92) | 14 => (-831) | 15 => 781 | 16 => (-544) | 17 => (-495) | 18 => 1521 | _ => 0)
  A    := fun g i j => sparseSymAt (entries_2 g) i.val j.val

set_option maxRecDepth 500000 in
set_option maxHeartbeats 8000000 in
theorem block_2_D_nonneg : ∀ k : Fin 19, 0 ≤ block_2.D k := by
  have h : allFin 19 (fun k => decide (0 ≤ block_2.D k)) = true := by decide
  intro k
  exact of_decide_eq_true ((allFin_true_iff.mp h) k)

def Qlo_2 : Fin 25 → Fin 25 → Int :=
  fun i => match i.val with
    | 0 => (fun j => match j.val with | 0 => 30947122960 | _ => 0)
    | 1 => (fun j => match j.val with | 0 => 557754335232 | 1 => 24654431479256 | _ => 0)
    | 2 => (fun j => match j.val with | 0 => 569962396689 | 1 => 5495250904 | 2 => 25078886956089 | _ => 0)
    | 3 => (fun j => match j.val with | 0 => 769490880000 | 1 => 19503893840000 | 2 => 19780640560000 | 3 => 33749600000000 | _ => 0)
    | 4 => (fun j => match j.val with | 0 => (-425993048592) | 1 => (-11839329931776) | 2 => (-9150516386184) | 3 => (-17698290240000) | 4 => 19491828794224 | _ => 0)
    | 5 => (fun j => match j.val with | 0 => (-425993568592) | 1 => (-11839329931776) | 2 => (-9150607736184) | 3 => (-17698290240000) | 4 => (-529171205776) | 5 => 19491928794224 | _ => 0)
    | 6 => (fun j => match j.val with | 0 => (-756388329389) | 1 => (-13982780924528) | 2 => (-14279524841303) | 3 => (-19716516320000) | 4 => 10853832397008 | 5 => 10853850987008 | 6 => 18543693245384 | _ => 0)
    | 7 => (fun j => match j.val with | 0 => 305449558403 | 1 => 4595997852480 | 2 => 6533669573089 | 3 => 7593660000000 | 4 => (-3183059688968) | 5 => (-5016990118968) | 6 => (-7465518262932) | 7 => 3213073526442 | _ => 0)
    | 8 => (fun j => match j.val with | 0 => 305449587584 | 1 => 4595997852480 | 2 => 6533678453839 | 3 => 7593660000000 | 4 => (-5016983288968) | 5 => (-3183069818968) | 6 => (-7465523385667) | 7 => 2949372481339 | 8 => 3213078746255 | _ => 0)
    | 9 => (fun j => match j.val with | 0 => 567345813436 | 1 => 9140112530864 | 2 => 9369016447941 | 3 => 11292616160000 | 4 => (-166826632304) | 5 => (-12715969622304) | 6 => (-13691632597993) | 7 => 6502044109889 | 8 => 4697901918335 | 9 => 17114481481385 | _ => 0)
    | 10 => (fun j => match j.val with | 0 => 567346310130 | 1 => 9140112530864 | 2 => 9369081818275 | 3 => 11292616160000 | 4 => (-12715989432304) | 5 => (-166829362304) | 6 => (-13691675656772) | 7 => 4697918548182 | 8 => 6502070755350 | 9 => 4771321336435 | 10 => 17114568237516 | _ => 0)
    | 11 => (fun j => match j.val with | 0 => 778488495072 | 1 => 11211524511496 | 2 => 11531916815864 | 3 => 12045232240000 | 4 => (-7161332986656) | 5 => (-7161332986656) | 6 => (-18572502674608) | 7 => 7684346454000 | 8 => 7684346454000 | 9 => 15679664707504 | 10 => 15679664707504 | 11 => 23240943386456 | _ => 0)
    | 12 => (fun j => match j.val with | 0 => (-434192147618) | 1 => (-115022227936) | 2 => (-12968295012954) | 3 => (-7235914240000) | 4 => 4197574032208 | 5 => 2844195882208 | 6 => 10390798408853 | 7 => (-4390717689692) | 8 => (-5107472664807) | 9 => (-6194112179035) | 10 => (-11096713357828) | 11 => (-12703208392256) | 12 => 12071910031647 | _ => 0)
    | 13 => (fun j => match j.val with | 0 => (-427986943077) | 1 => (-12683427563488) | 2 => (-183214458586) | 3 => (-7094165920000) | 4 => 2779397291336 | 5 => 7003752721336 | 6 => 10239890341498 | 7 => (-4326019698208) | 8 => (-3196508082074) | 9 => (-12392525634649) | 10 => (-4666027944639) | 11 => (-12540860616848) | 12 => 1194982271808 | 13 => 13337758080417 | _ => 0)
    | 14 => (fun j => match j.val with | 0 => (-434193955260) | 1 => (-115022227936) | 2 => (-12968228653864) | 3 => (-7235914240000) | 4 => 2844154432208 | 5 => 4197545072208 | 6 => 10390819896972 | 7 => (-5107478738080) | 8 => (-4390729922424) | 9 => (-11096728794104) | 10 => (-6194188072155) | 11 => (-12703208392256) | 12 => 8309204161081 | 13 => 6079406225175 | 14 => 12071997507460 | _ => 0)
    | 15 => (fun j => match j.val with | 0 => (-427985127456) | 1 => (-12683427563488) | 2 => (-183304331792) | 3 => (-7094165920000) | 4 => 7003828291336 | 5 => 2779397291336 | 6 => 10239863985664 | 7 => (-3196502852363) | 8 => (-4326002071963) | 9 => (-4666004733432) | 10 => (-12392423044232) | 11 => (-12540860616848) | 12 => 6079308646395 | 13 => 6685540131097 | 14 => 1195050130795 | 15 => 13337495072097 | _ => 0)
    | 16 => (fun j => match j.val with | 0 => (-427419852031) | 1 => (-9020535745856) | 2 => (-12020062821735) | 3 => (-17732039840000) | 4 => 9174791894328 | 5 => 9174849074328 | 6 => 10888595621243 | 7 => (-4321982721746) | 8 => (-4321991325752) | 9 => (-6467828930106) | 10 => (-6467890582589) | 11 => (-7198002818896) | 12 => 4991398377651 | 13 => 3461554298305 | 14 => 4991335114745 | 15 => 3461652819880 | 16 => 9519165265241 | _ => 0)
    | 17 => (fun j => match j.val with | 0 => (-206738041814) | 1 => (-7561906577864) | 2 => (-7625360051696) | 3 => (-15089446160000) | 4 => 7461461919304 | 5 => 7904013259304 | 6 => 5671788635678 | 7 => (-1866642776548) | 8 => (-2212692016156) | 9 => (-691138993744) | 10 => (-3057773112896) | 11 => (-223728334504) | 12 => 1659431688676 | 13 => (-1008590740962) | 14 => (-704862454872) | 15 => 1897166162282 | 16 => 7691150040492 | 17 => 8938778135029 | _ => 0)
    | 18 => (fun j => match j.val with | 0 => (-206738492520) | 1 => (-7561906577864) | 2 => (-7625306989322) | 3 => (-15089446160000) | 4 => 7903926019304 | 5 => 7461496619304 | 6 => 5671792876963 | 7 => (-2212687167968) | 8 => (-1866651214776) | 9 => (-3057751880214) | 10 => (-691207506245) | 11 => (-223728334504) | 12 => (-704782334079) | 13 => 1897122476708 | 14 => 1659357872579 | 15 => (-1008442272618) | 16 => 7691102862750 | 17 => 7367581294901 | 18 => 8938688840635 | _ => 0)
    | 19 => (fun j => match j.val with | 0 => (-212818689568) | 1 => (-637662054136) | 2 => (-5458640959945) | 3 => (-3135337840000) | 4 => 1610409236328 | 5 => 1610409856328 | 6 => 5067449647776 | 7 => (-2273711988187) | 8 => (-2273712829083) | 9 => (-4316744593442) | 10 => (-4316751137122) | 11 => (-6432233075096) | 12 => 4717805652623 | 13 => 2259868843610 | 14 => 4717807476390 | 15 => 2259861181040 | 16 => 2161923918945 | 17 => (-46056926926) | 18 => (-46054932886) | 19 => 2232338742363 | _ => 0)
    | 20 => (fun j => match j.val with | 0 => (-210555368498) | 1 => (-5332132366816) | 2 => (-686016647143) | 3 => (-3084713440000) | 4 => 2123467271064 | 5 => 2123450521064 | 6 => 5012479319375 | 7 => (-1905383705858) | 8 => (-1905381728555) | 9 => (-4274177674199) | 10 => (-4274164930429) | 11 => (-6372492826736) | 12 => 2271250161378 | 13 => 4640634844632 | 14 => 2271277125299 | 15 => 4640596422656 | 16 => 1591930714217 | 17 => (-57358189036) | 18 => (-57339707140) | 19 => 1314658118820 | 20 => 2199715756303 | _ => 0)
    | 21 => (fun j => match j.val with | 0 => (-213991134369) | 1 => (-850128112784) | 2 => (-948733415138) | 3 => 2477220640000 | 4 => 1766180672144 | 5 => (-3457363567856) | 6 => 4745183913585 | 7 => (-1942149145015) | 8 => (-2283392172547) | 9 => (-4256769698754) | 10 => (-6592291639012) | 11 => (-9283945553584) | 12 => 4653304053935 | 13 => 4833414344602 | 14 => 5150118811051 | 15 => 4870891668462 | 16 => (-834864753840) | 17 => (-4213285114135) | 18 => (-3543574391272) | 19 => 2622031892381 | 20 => 2603385603190 | 21 => 6419990619714 | _ => 0)
    | 22 => (fun j => match j.val with | 0 => (-213991050732) | 1 => (-850128112784) | 2 => (-948777291530) | 3 => 2477220640000 | 4 => (-3457298227856) | 5 => 1766159282144 | 6 => 4745186333692 | 7 => (-2283397529443) | 8 => (-1942146150745) | 9 => (-6592306428171) | 10 => (-4256730703709) | 11 => (-9283945553584) | 12 => 5150056723987 | 13 => 4870946647554 | 14 => 4653366211481 | 15 => 4833296500562 | 16 => (-834831685834) | 17 => (-3543582302843) | 18 => (-4213205187788) | 19 => 2622030979131 | 20 => 2603373708472 | 21 => 4860317655013 | 22 => 6419937121856 | _ => 0)
    | 23 => (fun j => match j.val with | 0 => (-756922158962) | 1 => (-13465486214584) | 2 => (-13764924431488) | 3 => (-18363157360000) | 4 => 10196762820744 | 5 => 10196772640744 | 6 => 18471736184217 | 7 => (-7470904456720) | 8 => (-7470909697681) | 9 => (-13964560126314) | 10 => (-13964605112827) | 11 => (-19269575461784) | 12 => 10731154600000 | 13 => 10578989501738 | 14 => 10731188819072 | 15 => 10578945691712 | 16 => 10231698947828 | 17 => 4745114303302 | 18 => 4745126669098 | 19 => 5272739032939 | 20 => 5217204078981 | 21 => 5478002646393 | 22 => 5477999556727 | 23 => 18527570950466 | _ => 0)
    | _ => (fun j => match j.val with | 0 => 304584570198 | 1 => 6398058708336 | 2 => 4701045321212 | 3 => 7573410240000 | 4 => (-4296610186968) | 5 => (-4296611996968) | 6 => (-7444455123972) | 7 => 2939849775860 | 8 => 2939851717338 | 9 => 5583877521743 | 10 => 5583894202095 | 11 => 7661965714656 | 12 => (-3810075548927) | 13 => (-4675579227467) | 14 => (-3810089421338) | 15 => (-4675560550605) | 16 => (-4102760367850) | 17 => (-2034734823792) | 18 => (-2034740709857) | 19 => (-1921590468681) | 20 => (-2245303504004) | 21 => (-2106126023332) | 22 => (-2106123897482) | 23 => (-7449710386753) | _ => 3064172157417)

def Qmat_2 (i j : Fin 25) : Int :=
  if j.val ≤ i.val then Qlo_2 i j else Qlo_2 j i

theorem block_2_Q_symm (i j : Fin 25) : Qmat_2 i j = Qmat_2 j i := by
  unfold Qmat_2
  by_cases h1 : j.val ≤ i.val
  · by_cases h2 : i.val ≤ j.val
    · have hij : i = j := Fin.ext (by omega)
      subst hij; simp
    · simp [h1, h2]
  · have h2 : i.val ≤ j.val := by omega
    simp [h1, h2]

def block_2_QrowOk (r : Fin 25) : Prop :=
  allFin (r.val + 1) (fun j => decide (matBlockQ block_2 r ⟨j.val, Nat.lt_of_lt_of_le j.isLt (Nat.succ_le_of_lt r.isLt)⟩ = Qlo_2 r ⟨j.val, Nat.lt_of_lt_of_le j.isLt (Nat.succ_le_of_lt r.isLt)⟩)) = true

instance block_2_QrowOk_dec (r : Fin 25) : Decidable (block_2_QrowOk r) :=
  inferInstanceAs (Decidable (_ = true))

set_option maxRecDepth 500000 in
set_option maxHeartbeats 16000000 in
theorem block_2_Qchk_0 :
    checkRange block_2_QrowOk 0 12 (by omega) = true := by
  decide

set_option maxRecDepth 500000 in
set_option maxHeartbeats 16000000 in
theorem block_2_Qchk_12 :
    checkRange block_2_QrowOk 12 12 (by omega) = true := by
  decide

set_option maxRecDepth 500000 in
set_option maxHeartbeats 16000000 in
theorem block_2_Qchk_24 :
    checkRange block_2_QrowOk 24 1 (by omega) = true := by
  decide

theorem block_2_Qrow_all (r : Fin 25) : block_2_QrowOk r := by
  have hrLt := r.isLt
  by_cases h0 : r.val < 12
  · exact checkRange_sound block_2_QrowOk 0 12 (by omega) block_2_Qchk_0 r (by omega) h0
  by_cases h12 : r.val < 24
  · exact checkRange_sound block_2_QrowOk 12 12 (by omega) block_2_Qchk_12 r (by omega) h12
  exact checkRange_sound block_2_QrowOk 24 1 (by omega) block_2_Qchk_24 r (by omega) (by omega)

theorem block_2_Q_eq_lo (i j : Fin 25) (hji : j.val ≤ i.val) : matBlockQ block_2 i j = Qlo_2 i j := by
  have hr := block_2_Qrow_all i
  have hj := of_decide_eq_true ((allFin_true_iff.mp hr) ⟨j.val, by omega⟩)
  have hfin : (⟨j.val, Nat.lt_of_lt_of_le (by omega : j.val < i.val + 1) (Nat.succ_le_of_lt i.isLt)⟩ : Fin 25) = j := Fin.ext rfl
  rwa [hfin] at hj

theorem block_2_Q_eq (i j : Fin 25) : matBlockQ block_2 i j = Qmat_2 i j := by
  unfold Qmat_2
  by_cases hji : j.val ≤ i.val
  · simp only [hji, ↓reduceIte]
    exact block_2_Q_eq_lo i j hji
  · simp only [hji, ↓reduceIte]
    rw [matBlockQ_symm block_2 i j]
    exact block_2_Q_eq_lo j i (by omega)

def fastTrace_2 (g : Fin 106) : Int :=
  sparseSymDot 25 Qmat_2 (entries_2 g)

theorem block_2_trace_eq (g : Fin 106) : matBlockTrace block_2 g = fastTrace_2 g := by
  unfold matBlockTrace fastTrace_2
  have hq : sumInt (fun i : Fin 25 => sumInt (fun j : Fin 25 => matBlockQ block_2 i j * sparseSymAt (entries_2 g) i.val j.val)) =
            sumInt (fun i : Fin 25 => sumInt (fun j : Fin 25 => Qmat_2 i j * sparseSymAt (entries_2 g) i.val j.val)) := by
    apply sumInt_congr; intro i
    apply sumInt_congr; intro j
    rw [block_2_Q_eq i j]
  change sumInt (fun i : Fin 25 => sumInt (fun j : Fin 25 => matBlockQ block_2 i j * sparseSymAt (entries_2 g) i.val j.val)) = _
  rw [hq]
  exact sumInt_sparseSymAt Qmat_2 block_2_Q_symm (entries_2 g)

def entries_3 : Fin 106 → List SE :=
  fun g => match g.val with
  | 1 => [SE.mk 0 1 144]
  | 2 => [SE.mk 2 2 32, SE.mk 3 4 32, SE.mk 5 6 32, SE.mk 7 7 (-32)]
  | 3 => [SE.mk 2 2 (-48)]
  | 4 => [SE.mk 8 9 24, SE.mk 10 11 24, SE.mk 12 13 24]
  | 5 => [SE.mk 8 13 (-8), SE.mk 9 12 (-8), SE.mk 10 11 (-8)]
  | 6 => [SE.mk 14 14 96]
  | 7 => [SE.mk 14 14 (-16)]
  | 8 => [SE.mk 2 3 (-8), SE.mk 2 4 (-8), SE.mk 2 5 8, SE.mk 2 6 8]
  | 10 => [SE.mk 0 0 (-12), SE.mk 0 1 (-12), SE.mk 0 2 (-12), SE.mk 1 1 (-12), SE.mk 1 2 (-12)]
  | 11 => [SE.mk 0 2 (-8), SE.mk 0 3 (-4), SE.mk 0 4 (-4), SE.mk 1 2 (-8), SE.mk 1 5 4, SE.mk 1 6 4, SE.mk 2 3 (-4), SE.mk 2 4 (-4), SE.mk 2 5 4, SE.mk 2 6 4]
  | 13 => [SE.mk 3 8 2, SE.mk 3 9 (-2), SE.mk 3 11 (-2), SE.mk 3 12 (-2), SE.mk 4 10 (-2), SE.mk 4 12 (-2), SE.mk 5 8 2, SE.mk 5 9 (-2), SE.mk 5 11 2, SE.mk 5 13 2, SE.mk 6 10 2, SE.mk 6 13 2, SE.mk 7 12 2, SE.mk 7 13 (-2)]
  | 14 => [SE.mk 2 3 2, SE.mk 2 4 2, SE.mk 2 5 (-2), SE.mk 2 6 (-2), SE.mk 3 4 (-2), SE.mk 3 6 2, SE.mk 3 7 2, SE.mk 3 9 (-2), SE.mk 3 11 (-2), SE.mk 4 5 2, SE.mk 4 7 (-2), SE.mk 4 8 (-2), SE.mk 4 10 (-2), SE.mk 5 6 (-2), SE.mk 5 7 2, SE.mk 5 8 2, SE.mk 5 11 2, SE.mk 6 7 (-2), SE.mk 6 9 2, SE.mk 6 10 2, SE.mk 7 12 2, SE.mk 7 13 (-2)]
  | 15 => [SE.mk 8 15 (-4), SE.mk 9 15 4, SE.mk 12 15 4, SE.mk 13 15 (-4)]
  | 16 => [SE.mk 8 10 (-2), SE.mk 8 11 (-2), SE.mk 8 12 2, SE.mk 8 13 2, SE.mk 9 10 (-2), SE.mk 9 11 (-2), SE.mk 9 12 2, SE.mk 9 13 2, SE.mk 10 12 (-2), SE.mk 10 13 (-2), SE.mk 11 12 (-2), SE.mk 11 13 (-2)]
  | 17 => [SE.mk 0 2 (-4), SE.mk 0 10 (-4), SE.mk 0 11 (-4), SE.mk 0 12 (-4), SE.mk 0 13 (-4), SE.mk 1 2 (-4), SE.mk 1 10 (-4), SE.mk 1 11 (-4), SE.mk 1 12 (-4), SE.mk 1 13 (-4)]
  | 18 => [SE.mk 3 9 (-2), SE.mk 3 11 (-2), SE.mk 3 14 (-2), SE.mk 4 8 (-2), SE.mk 4 10 (-2), SE.mk 4 14 (-2), SE.mk 5 8 2, SE.mk 5 11 2, SE.mk 5 14 2, SE.mk 6 9 2, SE.mk 6 10 2, SE.mk 6 14 2, SE.mk 7 12 2, SE.mk 7 13 (-2)]
  | 19 => [SE.mk 3 9 (-4), SE.mk 3 11 (-4), SE.mk 4 8 (-4), SE.mk 4 10 (-4), SE.mk 5 8 4, SE.mk 5 11 4, SE.mk 6 9 4, SE.mk 6 10 4, SE.mk 7 12 4, SE.mk 7 13 (-4)]
  | 20 => [SE.mk 0 14 (-24), SE.mk 1 14 (-24)]
  | 21 => [SE.mk 0 0 (-16), SE.mk 0 1 (-16), SE.mk 1 1 (-16)]
  | 22 => [SE.mk 0 5 8, SE.mk 0 6 8, SE.mk 1 3 (-8), SE.mk 1 4 (-8)]
  | 23 => [SE.mk 3 11 4, SE.mk 3 13 4, SE.mk 4 10 4, SE.mk 4 12 4, SE.mk 5 11 (-4), SE.mk 5 12 (-4), SE.mk 6 10 (-4), SE.mk 6 13 (-4), SE.mk 7 8 (-4), SE.mk 7 9 4, SE.mk 8 10 4, SE.mk 8 11 4, SE.mk 9 10 4, SE.mk 9 11 4, SE.mk 12 12 (-4), SE.mk 12 13 (-4), SE.mk 13 13 (-4)]
  | 24 => [SE.mk 0 4 4, SE.mk 0 5 (-4), SE.mk 0 7 4, SE.mk 0 9 (-4), SE.mk 0 13 4, SE.mk 1 3 4, SE.mk 1 6 (-4), SE.mk 1 7 (-4), SE.mk 1 8 (-4), SE.mk 1 12 4, SE.mk 2 3 4, SE.mk 2 4 4, SE.mk 2 5 (-4), SE.mk 2 6 (-4)]
  | 25 => [SE.mk 0 4 2, SE.mk 0 5 (-2), SE.mk 0 7 2, SE.mk 0 8 2, SE.mk 0 9 (-2), SE.mk 0 10 2, SE.mk 0 11 2, SE.mk 0 13 4, SE.mk 1 3 2, SE.mk 1 6 (-2), SE.mk 1 7 (-2), SE.mk 1 8 (-2), SE.mk 1 9 2, SE.mk 1 10 2, SE.mk 1 11 2, SE.mk 1 12 4, SE.mk 3 9 2, SE.mk 3 13 (-2), SE.mk 4 9 2, SE.mk 4 13 (-2), SE.mk 5 8 (-2), SE.mk 5 12 2, SE.mk 6 8 (-2), SE.mk 6 12 2]
  | 27 => [SE.mk 2 10 (-4), SE.mk 2 11 (-4), SE.mk 2 12 (-4), SE.mk 2 13 (-4)]
  | 28 => [SE.mk 2 10 (-4), SE.mk 2 11 (-4), SE.mk 2 12 (-4), SE.mk 2 13 (-4)]
  | 29 => [SE.mk 2 3 (-8), SE.mk 2 4 (-8), SE.mk 2 5 8, SE.mk 2 6 8, SE.mk 3 3 (-4), SE.mk 4 6 4, SE.mk 4 7 4, SE.mk 5 5 (-4), SE.mk 6 7 4]
  | 30 => [SE.mk 8 8 (-4), SE.mk 8 9 (-4), SE.mk 8 14 4, SE.mk 9 9 (-4), SE.mk 9 14 4, SE.mk 10 12 4, SE.mk 10 13 4, SE.mk 11 12 4, SE.mk 11 13 4, SE.mk 12 14 (-4), SE.mk 13 14 (-4)]
  | 31 => [SE.mk 0 1 (-16), SE.mk 0 3 (-8), SE.mk 0 4 (-8), SE.mk 1 5 8, SE.mk 1 6 8]
  | 32 => [SE.mk 0 2 8, SE.mk 0 4 4, SE.mk 0 5 (-4), SE.mk 0 7 4, SE.mk 1 2 8, SE.mk 1 3 4, SE.mk 1 6 (-4), SE.mk 1 7 (-4), SE.mk 3 4 (-4), SE.mk 3 6 4, SE.mk 3 7 4, SE.mk 4 5 4, SE.mk 4 7 (-4), SE.mk 5 6 (-4), SE.mk 5 7 4, SE.mk 6 7 (-4)]
  | 33 => [SE.mk 0 0 16, SE.mk 0 5 16, SE.mk 0 6 16, SE.mk 1 1 16, SE.mk 1 3 (-16), SE.mk 1 4 (-16)]
  | 34 => [SE.mk 3 4 (-8), SE.mk 3 6 8, SE.mk 3 7 8, SE.mk 4 5 8, SE.mk 4 7 (-8), SE.mk 5 6 (-8), SE.mk 5 7 8, SE.mk 6 7 (-8)]
  | 35 => [SE.mk 2 3 2, SE.mk 2 4 2, SE.mk 2 5 (-2), SE.mk 2 6 (-2), SE.mk 3 4 (-2), SE.mk 3 5 (-4), SE.mk 3 6 (-2), SE.mk 3 7 2, SE.mk 3 8 2, SE.mk 3 12 (-2), SE.mk 4 5 (-2), SE.mk 4 6 (-4), SE.mk 4 7 (-2), SE.mk 4 8 2, SE.mk 4 12 (-2), SE.mk 5 6 (-2), SE.mk 5 7 2, SE.mk 5 9 (-2), SE.mk 5 13 2, SE.mk 6 7 (-2), SE.mk 6 9 (-2), SE.mk 6 13 2]
  | 36 => [SE.mk 3 5 (-4), SE.mk 3 6 (-4), SE.mk 3 9 4, SE.mk 3 13 (-4), SE.mk 4 5 (-4), SE.mk 4 6 (-4), SE.mk 4 9 4, SE.mk 4 13 (-4), SE.mk 5 8 (-4), SE.mk 5 12 4, SE.mk 6 8 (-4), SE.mk 6 12 4]
  | 37 => [SE.mk 3 11 2, SE.mk 3 13 2, SE.mk 4 10 2, SE.mk 4 12 2, SE.mk 4 15 (-4), SE.mk 5 11 (-2), SE.mk 5 12 (-2), SE.mk 6 10 (-2), SE.mk 6 13 (-2), SE.mk 6 15 (-4), SE.mk 7 8 (-2), SE.mk 7 9 2, SE.mk 7 15 (-4), SE.mk 8 15 (-2), SE.mk 9 15 2, SE.mk 12 15 2, SE.mk 13 15 (-2)]
  | 38 => [SE.mk 2 8 (-4), SE.mk 2 9 (-4), SE.mk 2 12 4, SE.mk 2 13 4, SE.mk 8 10 (-2), SE.mk 8 11 (-2), SE.mk 8 12 2, SE.mk 8 13 2, SE.mk 9 10 (-2), SE.mk 9 11 (-2), SE.mk 9 12 2, SE.mk 9 13 2, SE.mk 10 12 (-2), SE.mk 10 13 (-2), SE.mk 11 12 (-2), SE.mk 11 13 (-2)]
  | 39 => [SE.mk 0 8 (-4), SE.mk 0 10 (-4), SE.mk 0 11 (-4), SE.mk 0 13 (-4), SE.mk 1 9 (-4), SE.mk 1 10 (-4), SE.mk 1 11 (-4), SE.mk 1 12 (-4)]
  | 40 => [SE.mk 3 5 12, SE.mk 3 7 (-12), SE.mk 4 4 (-12), SE.mk 5 7 (-12), SE.mk 6 6 (-12)]
  | 42 => [SE.mk 3 3 (-20), SE.mk 4 6 20, SE.mk 4 7 20, SE.mk 5 5 (-20), SE.mk 6 7 20]
  | 43 => [SE.mk 8 15 (-4), SE.mk 9 15 4, SE.mk 12 15 4, SE.mk 13 15 (-4), SE.mk 15 15 (-8)]
  | 44 => [SE.mk 8 12 (-8), SE.mk 9 13 (-8), SE.mk 10 10 (-8), SE.mk 11 11 (-8)]
  | 45 => [SE.mk 8 14 (-4), SE.mk 9 14 (-4), SE.mk 10 14 (-4), SE.mk 11 14 (-4)]
  | 46 => [SE.mk 3 3 (-4), SE.mk 3 8 (-4), SE.mk 3 10 (-4), SE.mk 4 6 4, SE.mk 4 7 4, SE.mk 4 9 (-4), SE.mk 4 11 (-4), SE.mk 5 5 (-4), SE.mk 5 9 4, SE.mk 5 10 4, SE.mk 6 7 4, SE.mk 6 8 4, SE.mk 6 11 4, SE.mk 7 12 (-4), SE.mk 7 13 4]
  | 47 => [SE.mk 8 10 (-4), SE.mk 8 11 (-4), SE.mk 8 12 4, SE.mk 8 13 4, SE.mk 9 10 (-4), SE.mk 9 11 (-4), SE.mk 9 12 4, SE.mk 9 13 4, SE.mk 10 12 (-4), SE.mk 10 13 (-4), SE.mk 11 12 (-4), SE.mk 11 13 (-4)]
  | 48 => [SE.mk 15 15 (-8)]
  | 49 => [SE.mk 3 8 (-4), SE.mk 3 10 (-4), SE.mk 4 9 (-4), SE.mk 4 11 (-4), SE.mk 5 9 4, SE.mk 5 10 4, SE.mk 6 8 4, SE.mk 6 11 4, SE.mk 7 12 (-4), SE.mk 7 13 4]
  | 51 => [SE.mk 8 12 (-8), SE.mk 9 13 (-8), SE.mk 10 10 (-8), SE.mk 11 11 (-8)]
  | 54 => [SE.mk 0 3 2, SE.mk 0 5 4, SE.mk 0 6 2, SE.mk 0 7 (-2), SE.mk 0 10 (-2), SE.mk 0 11 (-2), SE.mk 0 12 (-2), SE.mk 0 13 (-2), SE.mk 1 3 (-4), SE.mk 1 4 (-2), SE.mk 1 5 (-2), SE.mk 1 7 2, SE.mk 1 10 (-2), SE.mk 1 11 (-2), SE.mk 1 12 (-2), SE.mk 1 13 (-2), SE.mk 3 5 4, SE.mk 3 7 (-4), SE.mk 4 4 (-4), SE.mk 5 7 (-4), SE.mk 6 6 (-4)]
  | 55 => [SE.mk 3 14 (-2), SE.mk 3 15 2, SE.mk 4 14 (-2), SE.mk 4 15 2, SE.mk 5 14 2, SE.mk 5 15 2, SE.mk 6 14 2, SE.mk 6 15 2, SE.mk 8 15 2, SE.mk 9 15 (-2), SE.mk 12 15 (-2), SE.mk 13 15 2]
  | 56 => [SE.mk 0 9 (-8), SE.mk 0 13 8, SE.mk 0 15 4, SE.mk 1 8 (-8), SE.mk 1 12 8, SE.mk 1 15 (-4)]
  | 57 => [SE.mk 2 3 (-4), SE.mk 2 4 (-4), SE.mk 2 5 4, SE.mk 2 6 4, SE.mk 3 8 (-2), SE.mk 3 10 (-2), SE.mk 4 9 (-2), SE.mk 4 11 (-2), SE.mk 5 9 2, SE.mk 5 10 2, SE.mk 6 8 2, SE.mk 6 11 2, SE.mk 7 12 (-2), SE.mk 7 13 2]
  | 58 => [SE.mk 0 0 (-4), SE.mk 0 1 (-4), SE.mk 0 2 (-4), SE.mk 0 3 2, SE.mk 0 5 4, SE.mk 0 6 2, SE.mk 0 7 (-2), SE.mk 0 10 (-2), SE.mk 0 11 (-2), SE.mk 0 12 (-2), SE.mk 0 13 (-2), SE.mk 1 1 (-4), SE.mk 1 2 (-4), SE.mk 1 3 (-4), SE.mk 1 4 (-2), SE.mk 1 5 (-2), SE.mk 1 7 2, SE.mk 1 10 (-2), SE.mk 1 11 (-2), SE.mk 1 12 (-2), SE.mk 1 13 (-2)]
  | 59 => [SE.mk 3 4 (-2), SE.mk 3 6 2, SE.mk 3 7 2, SE.mk 3 11 (-2), SE.mk 3 13 (-2), SE.mk 4 5 2, SE.mk 4 7 (-2), SE.mk 4 8 (-2), SE.mk 4 9 2, SE.mk 4 10 (-2), SE.mk 4 13 (-2), SE.mk 5 6 (-2), SE.mk 5 7 2, SE.mk 5 11 2, SE.mk 5 12 2, SE.mk 6 7 (-2), SE.mk 6 8 (-2), SE.mk 6 9 2, SE.mk 6 10 2, SE.mk 6 12 2, SE.mk 7 12 2, SE.mk 7 13 (-2)]
  | 60 => [SE.mk 3 4 (-2), SE.mk 3 6 2, SE.mk 3 7 2, SE.mk 3 10 2, SE.mk 3 12 2, SE.mk 3 14 (-2), SE.mk 4 5 2, SE.mk 4 7 (-2), SE.mk 4 11 2, SE.mk 4 13 2, SE.mk 4 14 (-2), SE.mk 5 6 (-2), SE.mk 5 7 2, SE.mk 5 10 (-2), SE.mk 5 13 (-2), SE.mk 5 14 2, SE.mk 6 7 (-2), SE.mk 6 11 (-2), SE.mk 6 12 (-2), SE.mk 6 14 2, SE.mk 7 8 2, SE.mk 7 9 (-2)]
  | 61 => [SE.mk 3 9 (-2), SE.mk 3 11 (-2), SE.mk 3 15 2, SE.mk 4 8 (-2), SE.mk 4 10 (-2), SE.mk 4 15 2, SE.mk 5 8 2, SE.mk 5 11 2, SE.mk 5 15 2, SE.mk 6 9 2, SE.mk 6 10 2, SE.mk 6 15 2, SE.mk 7 12 2, SE.mk 7 13 (-2)]
  | 62 => [SE.mk 3 14 4, SE.mk 4 14 4, SE.mk 4 15 (-4), SE.mk 5 14 (-4), SE.mk 6 14 (-4), SE.mk 6 15 (-4), SE.mk 7 15 (-4)]
  | 63 => [SE.mk 0 0 (-4), SE.mk 0 1 (-4), SE.mk 0 3 (-4), SE.mk 0 4 (-8), SE.mk 0 6 (-4), SE.mk 0 7 (-4), SE.mk 1 1 (-4), SE.mk 1 4 4, SE.mk 1 5 4, SE.mk 1 6 8, SE.mk 1 7 4, SE.mk 3 3 (-4), SE.mk 4 6 4, SE.mk 4 7 4, SE.mk 5 5 (-4), SE.mk 6 7 4]
  | 64 => [SE.mk 0 0 (-4), SE.mk 0 1 (-4), SE.mk 0 10 (-4), SE.mk 0 11 (-4), SE.mk 0 12 (-4), SE.mk 0 13 (-4), SE.mk 0 15 (-8), SE.mk 1 1 (-4), SE.mk 1 10 (-4), SE.mk 1 11 (-4), SE.mk 1 12 (-4), SE.mk 1 13 (-4), SE.mk 1 15 8]
  | 65 => [SE.mk 0 5 4, SE.mk 0 6 4, SE.mk 0 14 (-8), SE.mk 0 15 (-4), SE.mk 1 3 (-4), SE.mk 1 4 (-4), SE.mk 1 14 (-8), SE.mk 1 15 4, SE.mk 3 15 (-4), SE.mk 5 15 (-4), SE.mk 7 15 4]
  | 66 => [SE.mk 2 14 (-16)]
  | 67 => [SE.mk 3 8 4, SE.mk 3 12 (-4), SE.mk 3 15 4, SE.mk 4 8 4, SE.mk 4 12 (-4), SE.mk 4 15 4, SE.mk 5 9 (-4), SE.mk 5 13 4, SE.mk 5 15 4, SE.mk 6 9 (-4), SE.mk 6 13 4, SE.mk 6 15 4]
  | 68 => [SE.mk 0 10 (-4), SE.mk 0 11 (-4), SE.mk 0 12 (-4), SE.mk 0 13 (-4), SE.mk 0 14 (-8), SE.mk 1 10 (-4), SE.mk 1 11 (-4), SE.mk 1 12 (-4), SE.mk 1 13 (-4), SE.mk 1 14 (-8)]
  | 69 => [SE.mk 3 5 4, SE.mk 3 7 (-4), SE.mk 4 4 (-4), SE.mk 5 7 (-4), SE.mk 6 6 (-4)]
  | 70 => [SE.mk 3 3 16, SE.mk 4 4 16, SE.mk 5 5 16, SE.mk 6 6 16, SE.mk 7 7 16]
  | 71 => [SE.mk 2 14 8, SE.mk 8 8 (-8), SE.mk 8 9 (-8), SE.mk 9 9 (-8), SE.mk 10 12 8, SE.mk 10 13 8, SE.mk 11 12 8, SE.mk 11 13 8]
  | 72 => [SE.mk 0 5 8, SE.mk 0 6 8, SE.mk 0 14 (-8), SE.mk 1 3 (-8), SE.mk 1 4 (-8), SE.mk 1 14 (-8), SE.mk 3 3 8, SE.mk 4 4 8, SE.mk 5 5 8, SE.mk 6 6 8, SE.mk 7 7 8]
  | 73 => [SE.mk 2 14 (-16)]
  | 74 => [SE.mk 3 15 (-4), SE.mk 5 15 (-4), SE.mk 7 15 4]
  | 75 => [SE.mk 15 15 24]
  | 77 => [SE.mk 0 1 32, SE.mk 0 2 8, SE.mk 0 4 8, SE.mk 0 5 (-8), SE.mk 0 7 8, SE.mk 1 2 8, SE.mk 1 3 8, SE.mk 1 6 (-8), SE.mk 1 7 (-8)]
  | 78 => [SE.mk 2 8 4, SE.mk 2 9 4, SE.mk 2 10 4, SE.mk 2 11 4, SE.mk 3 4 8, SE.mk 3 11 4, SE.mk 3 13 4, SE.mk 4 10 4, SE.mk 4 12 4, SE.mk 5 6 8, SE.mk 5 11 (-4), SE.mk 5 12 (-4), SE.mk 6 10 (-4), SE.mk 6 13 (-4), SE.mk 7 7 (-8), SE.mk 7 8 (-4), SE.mk 7 9 4]
  | 79 => [SE.mk 2 2 (-16), SE.mk 2 10 (-4), SE.mk 2 11 (-4), SE.mk 2 12 (-4), SE.mk 2 13 (-4)]
  | 80 => [SE.mk 3 4 16, SE.mk 4 15 (-8), SE.mk 5 6 16, SE.mk 6 15 (-8), SE.mk 7 7 (-16), SE.mk 7 15 (-8)]
  | 81 => [SE.mk 8 13 (-8), SE.mk 9 12 (-8), SE.mk 10 11 (-8)]
  | 82 => [SE.mk 0 0 (-12), SE.mk 0 1 (-12), SE.mk 0 8 (-12), SE.mk 0 12 12, SE.mk 1 1 (-12), SE.mk 1 9 (-12), SE.mk 1 13 12]
  | 83 => [SE.mk 2 8 (-12), SE.mk 2 9 (-12), SE.mk 2 12 12, SE.mk 2 13 12]
  | 84 => [SE.mk 10 14 12, SE.mk 11 14 12, SE.mk 12 14 12, SE.mk 13 14 12]
  | 85 => [SE.mk 8 14 (-4), SE.mk 9 14 (-4), SE.mk 10 14 (-4), SE.mk 11 14 (-4)]
  | 87 => [SE.mk 0 2 (-4), SE.mk 0 3 (-4), SE.mk 0 4 (-4), SE.mk 0 8 (-4), SE.mk 0 12 4, SE.mk 1 2 (-4), SE.mk 1 5 4, SE.mk 1 6 4, SE.mk 1 9 (-4), SE.mk 1 13 4, SE.mk 3 8 (-2), SE.mk 3 10 (-2), SE.mk 4 9 (-2), SE.mk 4 11 (-2), SE.mk 5 9 2, SE.mk 5 10 2, SE.mk 6 8 2, SE.mk 6 11 2, SE.mk 7 12 (-2), SE.mk 7 13 2]
  | 88 => [SE.mk 0 9 (-4), SE.mk 0 13 4, SE.mk 0 14 4, SE.mk 0 15 4, SE.mk 1 8 (-4), SE.mk 1 12 4, SE.mk 1 14 4, SE.mk 1 15 (-4), SE.mk 8 15 2, SE.mk 9 15 (-2), SE.mk 12 15 (-2), SE.mk 13 15 2]
  | 89 => [SE.mk 0 3 (-4), SE.mk 0 4 (-4), SE.mk 0 10 (-4), SE.mk 0 11 (-4), SE.mk 0 12 (-4), SE.mk 0 13 (-4), SE.mk 1 5 4, SE.mk 1 6 4, SE.mk 1 10 (-4), SE.mk 1 11 (-4), SE.mk 1 12 (-4), SE.mk 1 13 (-4), SE.mk 2 3 (-4), SE.mk 2 4 (-4), SE.mk 2 5 4, SE.mk 2 6 4]
  | 90 => [SE.mk 0 0 (-4), SE.mk 0 1 (-4), SE.mk 0 3 4, SE.mk 0 6 (-4), SE.mk 0 7 (-4), SE.mk 1 1 (-4), SE.mk 1 4 4, SE.mk 1 5 (-4), SE.mk 1 7 4]
  | 91 => [SE.mk 0 5 4, SE.mk 0 6 4, SE.mk 0 15 (-4), SE.mk 1 3 (-4), SE.mk 1 4 (-4), SE.mk 1 15 4]
  | 92 => [SE.mk 0 4 2, SE.mk 0 5 (-2), SE.mk 0 7 2, SE.mk 0 8 2, SE.mk 0 9 2, SE.mk 0 10 2, SE.mk 0 11 2, SE.mk 0 15 4, SE.mk 1 3 2, SE.mk 1 6 (-2), SE.mk 1 7 (-2), SE.mk 1 8 2, SE.mk 1 9 2, SE.mk 1 10 2, SE.mk 1 11 2, SE.mk 1 15 (-4), SE.mk 3 4 (-2), SE.mk 3 6 2, SE.mk 3 7 2, SE.mk 3 15 2, SE.mk 4 5 2, SE.mk 4 7 (-2), SE.mk 4 15 2, SE.mk 5 6 (-2), SE.mk 5 7 2, SE.mk 5 15 2, SE.mk 6 7 (-2), SE.mk 6 15 2]
  | 93 => [SE.mk 0 4 4, SE.mk 0 5 (-4), SE.mk 0 7 4, SE.mk 0 14 4, SE.mk 1 3 4, SE.mk 1 6 (-4), SE.mk 1 7 (-4), SE.mk 1 14 4, SE.mk 3 10 4, SE.mk 3 12 4, SE.mk 4 11 4, SE.mk 4 13 4, SE.mk 5 10 (-4), SE.mk 5 13 (-4), SE.mk 6 11 (-4), SE.mk 6 12 (-4), SE.mk 7 8 4, SE.mk 7 9 (-4)]
  | 94 => [SE.mk 0 0 16, SE.mk 1 1 16]
  | 95 => [SE.mk 0 4 8, SE.mk 0 5 (-8), SE.mk 0 7 8, SE.mk 0 15 8, SE.mk 1 3 8, SE.mk 1 6 (-8), SE.mk 1 7 (-8), SE.mk 1 15 (-8)]
  | 96 => [SE.mk 0 1 16, SE.mk 0 4 4, SE.mk 0 5 (-4), SE.mk 0 7 4, SE.mk 0 8 4, SE.mk 0 9 4, SE.mk 0 10 4, SE.mk 0 11 4, SE.mk 1 3 4, SE.mk 1 6 (-4), SE.mk 1 7 (-4), SE.mk 1 8 4, SE.mk 1 9 4, SE.mk 1 10 4, SE.mk 1 11 4, SE.mk 3 5 (-4), SE.mk 3 6 (-4), SE.mk 4 5 (-4), SE.mk 4 6 (-4)]
  | 97 => [SE.mk 3 4 8, SE.mk 3 14 8, SE.mk 4 14 8, SE.mk 5 6 8, SE.mk 5 14 (-8), SE.mk 6 14 (-8), SE.mk 7 7 (-8), SE.mk 8 8 8, SE.mk 9 9 8, SE.mk 10 10 8, SE.mk 11 11 8, SE.mk 12 12 8, SE.mk 13 13 8]
  | 98 => [SE.mk 3 4 8, SE.mk 4 15 (-8), SE.mk 5 6 8, SE.mk 6 15 (-8), SE.mk 7 7 (-8), SE.mk 7 15 (-8), SE.mk 15 15 (-8)]
  | 99 => [SE.mk 2 2 (-16), SE.mk 8 12 (-8), SE.mk 9 13 (-8), SE.mk 10 10 (-8), SE.mk 11 11 (-8)]
  | 100 => [SE.mk 2 10 (-8), SE.mk 2 11 (-8), SE.mk 2 12 (-8), SE.mk 2 13 (-8)]
  | 103 => [SE.mk 0 3 (-24), SE.mk 0 4 (-24), SE.mk 1 5 24, SE.mk 1 6 24]
  | 104 => [SE.mk 0 15 24, SE.mk 1 15 (-24)]
  | 105 => [SE.mk 4 15 (-16), SE.mk 6 15 (-16), SE.mk 7 15 (-16)]
  | _ => []

def block_3 : LdltMatBlock 106 where
  dim  := 16
  rank := 14
  D    := fun k => match k.val with | 0 => 111967 | 1 => 102159 | 2 => 47241 | 3 => 44786 | 4 => 1 | 5 => 1 | 6 => 1 | 7 => 1 | 8 => 1 | 9 => 1 | 10 => 1 | 11 => 1 | 12 => 1 | _ => 1
  L    := fun i => match i.val with
    | 0 => (fun k => match k.val with | 0 => 3847 | 1 => (-6305) | 2 => 5413 | 3 => 4408 | 4 => 3207 | 5 => 1382 | 6 => 1001 | 7 => 758 | 8 => 47 | 9 => 1336 | 10 => (-108) | 11 => 10000 | _ => 0)
    | 1 => (fun k => match k.val with | 0 => 3847 | 1 => 6305 | 2 => (-5413) | 3 => (-4408) | 4 => 3207 | 5 => 1324 | 6 => 1082 | 7 => 758 | 8 => 1336 | 9 => (-1) | 10 => 4313 | 11 => (-7092) | 12 => (-741) | _ => 10000)
    | 2 => (fun k => match k.val with | 0 => 10000 | _ => 0)
    | 3 => (fun k => match k.val with | 0 => 4861 | 1 => (-2151) | 2 => 2280 | 3 => 10000 | _ => 0)
    | 4 => (fun k => match k.val with | 0 => 4861 | 1 => 709 | 2 => (-1042) | 3 => (-8991) | 4 => 8055 | 5 => 2692 | 6 => 2301 | 7 => 823 | 8 => 2661 | 9 => 1297 | 10 => 10000 | _ => 0)
    | 5 => (fun k => match k.val with | 0 => (-4861) | 1 => (-2151) | 2 => 10000 | _ => 0)
    | 6 => (fun k => match k.val with | 0 => (-4861) | 1 => 709 | 2 => (-8762) | 3 => 1009 | 4 => (-8055) | 5 => (-2900) | 6 => (-2004) | 7 => (-823) | 8 => (-1391) | 9 => (-2614) | 10 => (-6418) | 11 => (-6271) | 12 => 10000 | _ => 0)
    | 7 => (fun k => match k.val with | 1 => 10000 | _ => 0)
    | 8 => (fun k => match k.val with | 0 => 2574 | 1 => (-200) | 2 => (-3197) | 3 => (-2603) | 4 => 1962 | 5 => 2057 | 6 => 1491 | 7 => (-803) | 8 => 10000 | _ => 0)
    | 9 => (fun k => match k.val with | 0 => 2574 | 1 => 200 | 2 => 3197 | 3 => 2603 | 4 => 1962 | 5 => 1973 | 6 => 1612 | 7 => (-803) | 8 => 361 | 9 => 10000 | _ => 0)
    | 10 => (fun k => match k.val with | 0 => 8093 | 2 => 3028 | 3 => (-3923) | 4 => 10000 | _ => 0)
    | 11 => (fun k => match k.val with | 0 => 8093 | 2 => (-3028) | 3 => 3923 | 4 => 3046 | 5 => 711 | 6 => 548 | 7 => 10000 | _ => 0)
    | 12 => (fun k => match k.val with | 0 => 5519 | 1 => (-2601) | 2 => (-1135) | 3 => (-924) | 4 => 4048 | 5 => 10000 | _ => 0)
    | 13 => (fun k => match k.val with | 0 => 5519 | 1 => 2601 | 2 => 1135 | 3 => 924 | 4 => 4048 | 5 => 2990 | 6 => 10000 | _ => 0)
    | 14 => (fun k => match k.val with | 0 => 623 | 4 => 519 | 5 => 219 | 6 => 168 | 7 => 123 | 8 => 112 | 9 => 108 | 10 => 339 | 11 => 238 | 12 => (-55) | 13 => 831 | _ => 0)
    | _ => (fun k => match k.val with | 1 => 922 | 2 => (-791) | 3 => (-644) | 5 => (-6) | 6 => 9 | 8 => 97 | 9 => (-101) | 10 => 325 | 11 => (-1181) | 12 => 51 | 13 => 654 | _ => 0)
  A    := fun g i j => sparseSymAt (entries_3 g) i.val j.val

set_option maxRecDepth 500000 in
set_option maxHeartbeats 8000000 in
theorem block_3_D_nonneg : ∀ k : Fin 14, 0 ≤ block_3.D k := by
  have h : allFin 14 (fun k => decide (0 ≤ block_3.D k)) = true := by decide
  intro k
  exact of_decide_eq_true ((allFin_true_iff.mp h) k)

def Qlo_3 : Fin 16 → Fin 16 → Int :=
  fun i => match i.val with
    | 0 => (fun j => match j.val with | 0 => 7972691219418 | _ => 0)
    | 1 => (fun j => match j.val with | 0 => (-4658542346390) | 1 => 7972760664835 | _ => 0)
    | 2 => (fun j => match j.val with | 0 => 4307370490000 | 1 => 4307370490000 | 2 => 11196700000000 | _ => 0)
    | 3 => (fun j => match j.val with | 0 => 6036497067174 | 1 => (-1848871476796) | 2 => 5442715870000 | 3 => 7842551162166 | _ => 0)
    | 4 => (fun j => match j.val with | 0 => (-404258733237) | 1 => 4591996775246 | 2 => 5442715870000 | 3 => (-1649036856134) | 4 => 6368951310425 | _ => 0)
    | 5 => (fun j => match j.val with | 0 => 1848828511556 | 1 => (-6036454101934) | 2 => (-5442715870000) | 3 => (-1095940021048) | 4 => (-3293753906788) | 5 => 7842473547766 | _ => 0)
    | 6 => (fun j => match j.val with | 0 => (-4591972660658) | 1 => 404224088909 | 2 => (-5442715870000) | 3 => (-3293362410548) | 4 => (-2569484491665) | 5 => (-1649350737974) | 6 => 6369737093968 | _ => 0)
    | 7 => (fun j => match j.val with | 0 => (-6441124950000) | 1 => 6441124950000 | 3 => (-2197440090000) | 4 => 724307310000 | 5 => (-2197440090000) | 6 => 724307310000 | 7 => 10215900000000 | _ => 0)
    | 8 => (fun j => match j.val with | 0 => (-93848046014) | 1 => 2311316243181 | 2 => 2882030580000 | 3 => (-65222920822) | 4 => 2592044775426 | 5 => (-2867301033138) | 6 => (-209786099591) | 7 => (-204318000000) | 8 => 1532325642518 | _ => 0)
    | 9 => (fun j => match j.val with | 0 => 2311316263716 | 1 => (-93848022547) | 2 => 2882030580000 | 3 => 2867133050698 | 4 => 209954169916 | 5 => 65390903262 | 6 => (-2592212773930) | 7 => 204318000000 | 8 => (-48530785145) | 9 => 1532325809782 | _ => 0)
    | 10 => (fun j => match j.val with | 0 => 3485827974457 | 1 => 3486146040657 | 2 => 9061489310000 | 3 => 2973979479031 | 4 => 5835494876873 | 5 => (-2974332473591) | 6 => (-5835514084869) | 8 => 2332465041272 | 9 => 2332428895516 | 10 => 8455959183721 | _ => 0)
    | 11 => (fun j => match j.val with | 0 => 3486132850329 | 1 => 3485814787279 | 2 => 9061489310000 | 3 => 5835600428151 | 4 => 2974201520799 | 5 => (-5835247433591) | 6 => (-2974182297935) | 8 => 2332409501363 | 9 => 2332445653703 | 10 => 6211097873445 | 11 => 8455969267662 | _ => 0)
    | 12 => (fun j => match j.val with | 0 => 3579951025195 | 1 => 1174577545539 | 2 => 6179458730000 | 3 => 3039316156262 | 4 => 3243440533056 | 5 => (-2968466071244) | 6 => (-2764237927330) | 7 => (-2657155590000) | 8 => 1922900790665 | 9 => 1258340747891 | 10 => 5001062127881 | 11 => 5001069692705 | 12 => 4200780077511 | _ => 0)
    | 13 => (fun j => match j.val with | 0 => 1174578447719 | 1 => 3579951983955 | 2 => 6179458730000 | 3 => 2968353621044 | 4 => 2764352436610 | 5 => (-3039203706062) | 6 => (-3243554774256) | 7 => 2657155590000 | 8 => 1258342078321 | 9 => 1922902239935 | 10 => 5001090732497 | 11 => 5001041583979 | 12 => 2620269141271 | 13 => 4200789017611 | _ => 0)
    | 14 => (fun j => match j.val with | 0 => 268353902960 | 1 => 268359685416 | 2 => 697554410000 | 3 => 339081198701 | 4 => 339090284699 | 5 => (-339081198701) | 6 => (-339091108551) | 8 => 179553245614 | 9 => 179553247978 | 10 => 564535974013 | 11 => 564533842660 | 12 => 384984569791 | 13 => 384984714601 | 14 => 43458889777 | _ => 0)
    | _ => (fun j => match j.val with | 0 => (-923291028825) | 1 => 923295465138 | 3 => (-576224014978) | 4 => 365041663505 | 5 => (-576280286298) | 6 => 365100511800 | 7 => 941905980000 | 8 => 175703372736 | 9 => (-175703373972) | 10 => (-1298836) | 11 => 1299502 | 12 => (-175927366197) | 13 => 175927378257 | 14 => 369920 | 15 => 134977844403 | _ => 0)

def Qmat_3 (i j : Fin 16) : Int :=
  if j.val ≤ i.val then Qlo_3 i j else Qlo_3 j i

theorem block_3_Q_symm (i j : Fin 16) : Qmat_3 i j = Qmat_3 j i := by
  unfold Qmat_3
  by_cases h1 : j.val ≤ i.val
  · by_cases h2 : i.val ≤ j.val
    · have hij : i = j := Fin.ext (by omega)
      subst hij; simp
    · simp [h1, h2]
  · have h2 : i.val ≤ j.val := by omega
    simp [h1, h2]

def block_3_QrowOk (r : Fin 16) : Prop :=
  allFin (r.val + 1) (fun j => decide (matBlockQ block_3 r ⟨j.val, Nat.lt_of_lt_of_le j.isLt (Nat.succ_le_of_lt r.isLt)⟩ = Qlo_3 r ⟨j.val, Nat.lt_of_lt_of_le j.isLt (Nat.succ_le_of_lt r.isLt)⟩)) = true

instance block_3_QrowOk_dec (r : Fin 16) : Decidable (block_3_QrowOk r) :=
  inferInstanceAs (Decidable (_ = true))

set_option maxRecDepth 500000 in
set_option maxHeartbeats 16000000 in
theorem block_3_Qchk_0 :
    checkRange block_3_QrowOk 0 12 (by omega) = true := by
  decide

set_option maxRecDepth 500000 in
set_option maxHeartbeats 16000000 in
theorem block_3_Qchk_12 :
    checkRange block_3_QrowOk 12 4 (by omega) = true := by
  decide

theorem block_3_Qrow_all (r : Fin 16) : block_3_QrowOk r := by
  have hrLt := r.isLt
  by_cases h0 : r.val < 12
  · exact checkRange_sound block_3_QrowOk 0 12 (by omega) block_3_Qchk_0 r (by omega) h0
  exact checkRange_sound block_3_QrowOk 12 4 (by omega) block_3_Qchk_12 r (by omega) (by omega)

theorem block_3_Q_eq_lo (i j : Fin 16) (hji : j.val ≤ i.val) : matBlockQ block_3 i j = Qlo_3 i j := by
  have hr := block_3_Qrow_all i
  have hj := of_decide_eq_true ((allFin_true_iff.mp hr) ⟨j.val, by omega⟩)
  have hfin : (⟨j.val, Nat.lt_of_lt_of_le (by omega : j.val < i.val + 1) (Nat.succ_le_of_lt i.isLt)⟩ : Fin 16) = j := Fin.ext rfl
  rwa [hfin] at hj

theorem block_3_Q_eq (i j : Fin 16) : matBlockQ block_3 i j = Qmat_3 i j := by
  unfold Qmat_3
  by_cases hji : j.val ≤ i.val
  · simp only [hji, ↓reduceIte]
    exact block_3_Q_eq_lo i j hji
  · simp only [hji, ↓reduceIte]
    rw [matBlockQ_symm block_3 i j]
    exact block_3_Q_eq_lo j i (by omega)

def fastTrace_3 (g : Fin 106) : Int :=
  sparseSymDot 16 Qmat_3 (entries_3 g)

theorem block_3_trace_eq (g : Fin 106) : matBlockTrace block_3 g = fastTrace_3 g := by
  unfold matBlockTrace fastTrace_3
  have hq : sumInt (fun i : Fin 16 => sumInt (fun j : Fin 16 => matBlockQ block_3 i j * sparseSymAt (entries_3 g) i.val j.val)) =
            sumInt (fun i : Fin 16 => sumInt (fun j : Fin 16 => Qmat_3 i j * sparseSymAt (entries_3 g) i.val j.val)) := by
    apply sumInt_congr; intro i
    apply sumInt_congr; intro j
    rw [block_3_Q_eq i j]
  change sumInt (fun i : Fin 16 => sumInt (fun j : Fin 16 => matBlockQ block_3 i j * sparseSymAt (entries_3 g) i.val j.val)) = _
  rw [hq]
  exact sumInt_sparseSymAt Qmat_3 block_3_Q_symm (entries_3 g)

def entries_4 : Fin 106 → List SE :=
  fun g => match g.val with
  | 1 => [SE.mk 0 0 72]
  | 2 => [SE.mk 1 2 16, SE.mk 6 7 32]
  | 3 => [SE.mk 1 6 48, SE.mk 6 6 48]
  | 4 => [SE.mk 8 8 24, SE.mk 9 10 24]
  | 5 => [SE.mk 3 11 8, SE.mk 3 12 8, SE.mk 4 10 8, SE.mk 4 11 8, SE.mk 8 12 8, SE.mk 9 12 8, SE.mk 11 11 8, SE.mk 11 12 8]
  | 7 => [SE.mk 13 13 16, SE.mk 14 15 16]
  | 8 => [SE.mk 1 1 4, SE.mk 1 4 4, SE.mk 1 11 8, SE.mk 2 4 4, SE.mk 3 4 4, SE.mk 3 6 8, SE.mk 6 6 8, SE.mk 6 11 8, SE.mk 6 12 8, SE.mk 7 12 8, SE.mk 11 12 8]
  | 9 => [SE.mk 3 4 24, SE.mk 11 12 48]
  | 10 => [SE.mk 0 1 12, SE.mk 0 6 24, SE.mk 1 6 12, SE.mk 6 6 12]
  | 11 => [SE.mk 0 1 2, SE.mk 0 4 2, SE.mk 0 6 4, SE.mk 0 12 4, SE.mk 1 1 4, SE.mk 1 4 2, SE.mk 1 6 8, SE.mk 1 7 4, SE.mk 1 11 4, SE.mk 2 6 4, SE.mk 3 6 4, SE.mk 6 6 16, SE.mk 6 7 4, SE.mk 6 11 4, SE.mk 6 12 4]
  | 12 => [SE.mk 13 14 12, SE.mk 13 15 12, SE.mk 14 15 12]
  | 13 => [SE.mk 2 11 2, SE.mk 2 12 2, SE.mk 3 7 2, SE.mk 3 8 2, SE.mk 3 10 2, SE.mk 3 12 2, SE.mk 4 7 2, SE.mk 4 8 2, SE.mk 4 11 2, SE.mk 4 15 2, SE.mk 7 11 2, SE.mk 7 12 2, SE.mk 8 11 2, SE.mk 8 14 2, SE.mk 9 11 4, SE.mk 9 12 2, SE.mk 9 15 2, SE.mk 10 11 2, SE.mk 10 12 2, SE.mk 10 13 2, SE.mk 11 12 2, SE.mk 12 13 2, SE.mk 12 14 2]
  | 14 => [SE.mk 1 3 2, SE.mk 1 7 2, SE.mk 1 9 2, SE.mk 1 11 2, SE.mk 2 6 2, SE.mk 2 11 2, SE.mk 2 12 4, SE.mk 3 6 2, SE.mk 3 7 2, SE.mk 3 12 2, SE.mk 4 7 4, SE.mk 4 10 2, SE.mk 4 11 2, SE.mk 6 7 2, SE.mk 6 8 2, SE.mk 6 10 2, SE.mk 6 11 6, SE.mk 7 11 2, SE.mk 7 12 4, SE.mk 8 12 2, SE.mk 9 12 2, SE.mk 11 12 2]
  | 15 => [SE.mk 8 13 4, SE.mk 8 14 4, SE.mk 9 15 8, SE.mk 10 13 4, SE.mk 10 14 4, SE.mk 13 15 4, SE.mk 14 14 4]
  | 16 => [SE.mk 3 8 2, SE.mk 3 15 2, SE.mk 4 8 2, SE.mk 4 15 2, SE.mk 8 14 2, SE.mk 8 15 2, SE.mk 9 11 2, SE.mk 9 12 2, SE.mk 9 13 2, SE.mk 9 15 2, SE.mk 10 11 2, SE.mk 10 12 2, SE.mk 10 13 2, SE.mk 10 14 2, SE.mk 11 13 2, SE.mk 11 14 2, SE.mk 12 13 2, SE.mk 12 14 2, SE.mk 13 14 2, SE.mk 13 15 2, SE.mk 14 15 2]
  | 17 => [SE.mk 0 4 4, SE.mk 0 12 8, SE.mk 1 10 4, SE.mk 1 11 4, SE.mk 3 6 4, SE.mk 3 8 4, SE.mk 4 12 4, SE.mk 6 8 4, SE.mk 6 9 4, SE.mk 6 11 4, SE.mk 9 11 4, SE.mk 10 11 4, SE.mk 12 12 4]
  | 18 => [SE.mk 2 5 2, SE.mk 2 13 2, SE.mk 5 7 4, SE.mk 5 13 2, SE.mk 5 14 2, SE.mk 5 15 2, SE.mk 7 14 2, SE.mk 7 15 2, SE.mk 8 13 2, SE.mk 8 14 2, SE.mk 9 14 2, SE.mk 9 15 2, SE.mk 10 13 2, SE.mk 10 15 2]
  | 19 => [SE.mk 2 4 2, SE.mk 2 5 2, SE.mk 3 4 2, SE.mk 3 5 2, SE.mk 3 9 4, SE.mk 4 10 4, SE.mk 5 7 4, SE.mk 5 11 4, SE.mk 7 12 4, SE.mk 8 11 4, SE.mk 8 12 4, SE.mk 9 12 4, SE.mk 10 11 4, SE.mk 11 12 4]
  | 20 => [SE.mk 0 5 12, SE.mk 5 5 12]
  | 21 => [SE.mk 0 0 24, SE.mk 0 1 8, SE.mk 0 6 16]
  | 22 => [SE.mk 0 1 4, SE.mk 0 6 8, SE.mk 1 1 4, SE.mk 1 7 8, SE.mk 2 6 8, SE.mk 6 6 8, SE.mk 6 7 8]
  | 23 => [SE.mk 2 10 4, SE.mk 7 8 4, SE.mk 7 9 4, SE.mk 8 9 4, SE.mk 8 10 4, SE.mk 8 13 4, SE.mk 9 10 4, SE.mk 9 15 4, SE.mk 10 14 4]
  | 24 => [SE.mk 0 1 4, SE.mk 0 6 8, SE.mk 1 2 4, SE.mk 1 6 4, SE.mk 1 9 4, SE.mk 2 7 4, SE.mk 6 6 4, SE.mk 6 7 8, SE.mk 6 8 4, SE.mk 6 10 4, SE.mk 7 7 4]
  | 25 => [SE.mk 0 3 2, SE.mk 0 8 2, SE.mk 0 9 2, SE.mk 0 10 2, SE.mk 0 11 4, SE.mk 2 8 2, SE.mk 2 12 2, SE.mk 3 10 2, SE.mk 4 7 2, SE.mk 4 8 2, SE.mk 7 9 2, SE.mk 7 10 2, SE.mk 7 12 2, SE.mk 8 9 2, SE.mk 8 10 2, SE.mk 8 11 2, SE.mk 9 10 2, SE.mk 9 11 2, SE.mk 9 12 2, SE.mk 10 12 2]
  | 26 => [SE.mk 8 9 20, SE.mk 10 10 20]
  | 27 => [SE.mk 1 4 2, SE.mk 1 11 2, SE.mk 1 12 2, SE.mk 1 13 2, SE.mk 3 4 2, SE.mk 3 6 2, SE.mk 3 8 2, SE.mk 3 11 4, SE.mk 3 13 2, SE.mk 4 6 2, SE.mk 4 9 2, SE.mk 4 12 4, SE.mk 6 11 2, SE.mk 6 12 6, SE.mk 6 14 2, SE.mk 6 15 2, SE.mk 8 12 2, SE.mk 9 11 2, SE.mk 10 11 2, SE.mk 10 12 2, SE.mk 11 11 4, SE.mk 11 12 4, SE.mk 11 14 2, SE.mk 11 15 2, SE.mk 12 12 4]
  | 28 => [SE.mk 1 13 4, SE.mk 1 15 4, SE.mk 6 13 4, SE.mk 6 14 8, SE.mk 6 15 4, SE.mk 8 14 4, SE.mk 9 13 4, SE.mk 10 15 4, SE.mk 13 14 4, SE.mk 15 15 4]
  | 29 => [SE.mk 1 6 4, SE.mk 1 7 4, SE.mk 1 12 4, SE.mk 1 13 4, SE.mk 2 6 4, SE.mk 2 11 4, SE.mk 3 7 4, SE.mk 4 6 4, SE.mk 6 6 4, SE.mk 6 7 4, SE.mk 6 12 4, SE.mk 6 14 4, SE.mk 6 15 4, SE.mk 7 11 4]
  | 30 => [SE.mk 8 9 4, SE.mk 8 10 4, SE.mk 8 13 4, SE.mk 9 10 4, SE.mk 9 15 4, SE.mk 10 14 4, SE.mk 13 13 4, SE.mk 14 15 4]
  | 31 => [SE.mk 0 0 12, SE.mk 0 2 4, SE.mk 0 3 4, SE.mk 0 4 4, SE.mk 0 7 8, SE.mk 0 11 8, SE.mk 0 12 8]
  | 32 => [SE.mk 0 2 2, SE.mk 0 3 2, SE.mk 0 7 4, SE.mk 0 11 4, SE.mk 1 2 2, SE.mk 1 3 2, SE.mk 1 7 4, SE.mk 2 6 4, SE.mk 2 12 4, SE.mk 4 7 4, SE.mk 6 7 8, SE.mk 6 11 4, SE.mk 7 12 4]
  | 33 => [SE.mk 0 3 8, SE.mk 0 11 16, SE.mk 2 4 8, SE.mk 7 12 16]
  | 34 => [SE.mk 2 2 4, SE.mk 2 3 4, SE.mk 2 4 4, SE.mk 2 5 4, SE.mk 5 7 8, SE.mk 7 7 8, SE.mk 7 11 8, SE.mk 7 12 8]
  | 35 => [SE.mk 1 2 2, SE.mk 1 7 2, SE.mk 1 8 2, SE.mk 1 14 2, SE.mk 2 6 2, SE.mk 2 7 4, SE.mk 2 10 2, SE.mk 2 15 2, SE.mk 6 7 6, SE.mk 6 9 2, SE.mk 6 10 2, SE.mk 6 13 2, SE.mk 6 15 2, SE.mk 7 7 4, SE.mk 7 8 2, SE.mk 7 9 2, SE.mk 7 13 2, SE.mk 7 14 2]
  | 36 => [SE.mk 2 8 4, SE.mk 2 15 4, SE.mk 7 9 4, SE.mk 7 10 4, SE.mk 7 13 4, SE.mk 7 14 4, SE.mk 8 15 4, SE.mk 9 13 4, SE.mk 10 14 4]
  | 37 => [SE.mk 2 12 2, SE.mk 2 15 2, SE.mk 3 9 2, SE.mk 3 14 2, SE.mk 4 7 2, SE.mk 4 10 2, SE.mk 7 12 2, SE.mk 7 13 2, SE.mk 7 14 2, SE.mk 8 8 4, SE.mk 8 11 2, SE.mk 8 12 2, SE.mk 9 10 4, SE.mk 9 12 2, SE.mk 10 11 2, SE.mk 11 13 2, SE.mk 11 15 2]
  | 38 => [SE.mk 1 8 2, SE.mk 1 9 2, SE.mk 1 11 2, SE.mk 1 14 2, SE.mk 3 6 2, SE.mk 3 15 2, SE.mk 4 8 2, SE.mk 4 10 2, SE.mk 6 8 2, SE.mk 6 9 2, SE.mk 6 10 4, SE.mk 6 11 2, SE.mk 6 13 2, SE.mk 6 15 2, SE.mk 8 9 2, SE.mk 8 10 2, SE.mk 8 12 2, SE.mk 9 10 2, SE.mk 9 12 4, SE.mk 10 12 2, SE.mk 11 13 2, SE.mk 11 14 2]
  | 39 => [SE.mk 0 13 4, SE.mk 0 14 4, SE.mk 0 15 4, SE.mk 8 9 8, SE.mk 8 14 4, SE.mk 9 13 4, SE.mk 10 10 8, SE.mk 10 15 4]
  | 40 => [SE.mk 2 13 12, SE.mk 7 14 12, SE.mk 7 15 12]
  | 41 => [SE.mk 3 13 12, SE.mk 4 12 12, SE.mk 11 14 12, SE.mk 11 15 12, SE.mk 12 12 12]
  | 42 => [SE.mk 2 7 20, SE.mk 7 7 20]
  | 43 => [SE.mk 8 8 4, SE.mk 8 15 4, SE.mk 9 10 4, SE.mk 9 14 4, SE.mk 10 13 4]
  | 44 => [SE.mk 3 8 4, SE.mk 3 11 4, SE.mk 4 9 4, SE.mk 4 14 4, SE.mk 8 12 4, SE.mk 9 11 4, SE.mk 10 11 4, SE.mk 10 12 4, SE.mk 11 11 4, SE.mk 12 13 4, SE.mk 12 15 4]
  | 45 => [SE.mk 5 8 2, SE.mk 5 9 2, SE.mk 5 10 2, SE.mk 5 13 2, SE.mk 5 14 2, SE.mk 5 15 2, SE.mk 8 14 2, SE.mk 9 15 2, SE.mk 10 13 2, SE.mk 13 14 2, SE.mk 13 15 2, SE.mk 14 15 2]
  | 46 => [SE.mk 2 8 4, SE.mk 2 11 4, SE.mk 3 7 4, SE.mk 4 9 4, SE.mk 7 9 4, SE.mk 7 10 4, SE.mk 7 11 4, SE.mk 8 12 4, SE.mk 10 12 4]
  | 47 => [SE.mk 5 8 4, SE.mk 5 9 4, SE.mk 5 10 4, SE.mk 8 9 4, SE.mk 8 10 8, SE.mk 9 9 4, SE.mk 9 10 4]
  | 49 => [SE.mk 2 13 4, SE.mk 7 14 4, SE.mk 7 15 4, SE.mk 8 9 4, SE.mk 8 14 4, SE.mk 9 13 4, SE.mk 10 10 4, SE.mk 10 15 4]
  | 50 => [SE.mk 3 13 4, SE.mk 4 14 4, SE.mk 11 14 4, SE.mk 11 15 4, SE.mk 12 13 4, SE.mk 12 15 4, SE.mk 13 14 8, SE.mk 15 15 8]
  | 51 => [SE.mk 8 14 8, SE.mk 9 13 8, SE.mk 10 15 8]
  | 52 => [SE.mk 13 14 12, SE.mk 15 15 12]
  | 54 => [SE.mk 0 3 2, SE.mk 0 11 4, SE.mk 0 13 2, SE.mk 0 14 2, SE.mk 0 15 2, SE.mk 2 4 2, SE.mk 2 8 2, SE.mk 2 11 2, SE.mk 2 13 2, SE.mk 3 7 2, SE.mk 4 9 2, SE.mk 7 9 2, SE.mk 7 10 2, SE.mk 7 11 2, SE.mk 7 12 4, SE.mk 7 14 2, SE.mk 7 15 2, SE.mk 8 12 2, SE.mk 10 12 2]
  | 55 => [SE.mk 2 8 2, SE.mk 2 15 2, SE.mk 7 9 2, SE.mk 7 10 2, SE.mk 7 13 2, SE.mk 7 14 2, SE.mk 8 15 2, SE.mk 9 13 2, SE.mk 10 14 2]
  | 56 => [SE.mk 0 1 2, SE.mk 0 4 2, SE.mk 0 6 4, SE.mk 0 12 4, SE.mk 1 4 2, SE.mk 1 9 4, SE.mk 3 9 4, SE.mk 6 8 4, SE.mk 6 10 4, SE.mk 6 12 4, SE.mk 8 11 4, SE.mk 10 11 4]
  | 57 => [SE.mk 1 10 2, SE.mk 1 11 2, SE.mk 1 13 2, SE.mk 1 15 2, SE.mk 2 4 2, SE.mk 2 13 2, SE.mk 3 6 2, SE.mk 3 8 2, SE.mk 4 14 2, SE.mk 6 8 2, SE.mk 6 9 2, SE.mk 6 11 2, SE.mk 6 13 2, SE.mk 6 14 4, SE.mk 6 15 2, SE.mk 7 12 4, SE.mk 7 14 2, SE.mk 7 15 2, SE.mk 9 11 2, SE.mk 10 11 2, SE.mk 12 13 2, SE.mk 12 15 2]
  | 58 => [SE.mk 0 1 2, SE.mk 0 3 2, SE.mk 0 4 2, SE.mk 0 6 4, SE.mk 0 8 2, SE.mk 0 9 2, SE.mk 0 10 2, SE.mk 0 11 4, SE.mk 0 12 4, SE.mk 1 7 2, SE.mk 1 8 2, SE.mk 1 12 2, SE.mk 2 6 2, SE.mk 2 11 2, SE.mk 3 7 2, SE.mk 4 6 2, SE.mk 6 7 2, SE.mk 6 9 2, SE.mk 6 10 2, SE.mk 6 12 2, SE.mk 7 11 2]
  | 59 => [SE.mk 2 5 2, SE.mk 2 9 2, SE.mk 2 13 2, SE.mk 2 14 2, SE.mk 5 7 4, SE.mk 5 8 2, SE.mk 5 9 2, SE.mk 5 10 2, SE.mk 7 8 2, SE.mk 7 10 2, SE.mk 7 13 2, SE.mk 7 14 2, SE.mk 7 15 4, SE.mk 8 9 2, SE.mk 8 10 2, SE.mk 9 10 2]
  | 60 => [SE.mk 2 8 2, SE.mk 2 11 2, SE.mk 2 12 2, SE.mk 2 15 2, SE.mk 3 7 2, SE.mk 3 10 2, SE.mk 4 7 2, SE.mk 4 13 2, SE.mk 7 9 2, SE.mk 7 10 2, SE.mk 7 11 2, SE.mk 7 12 2, SE.mk 7 13 2, SE.mk 7 14 2, SE.mk 8 11 2, SE.mk 9 11 2, SE.mk 12 14 2, SE.mk 12 15 2]
  | 61 => [SE.mk 1 7 2, SE.mk 1 9 2, SE.mk 1 13 2, SE.mk 1 14 2, SE.mk 2 6 2, SE.mk 2 15 2, SE.mk 6 7 2, SE.mk 6 8 2, SE.mk 6 10 2, SE.mk 6 13 2, SE.mk 6 14 2, SE.mk 6 15 4, SE.mk 7 13 2, SE.mk 7 14 2, SE.mk 8 15 2, SE.mk 9 14 2, SE.mk 10 13 2]
  | 62 => [SE.mk 2 15 4, SE.mk 7 13 4, SE.mk 7 14 4, SE.mk 13 13 4, SE.mk 14 14 4, SE.mk 15 15 4]
  | 63 => [SE.mk 0 2 4, SE.mk 0 7 8, SE.mk 0 13 4, SE.mk 0 14 4, SE.mk 0 15 4, SE.mk 2 7 8, SE.mk 7 7 8]
  | 64 => [SE.mk 0 8 4, SE.mk 0 9 4, SE.mk 0 10 4, SE.mk 0 13 4, SE.mk 0 14 4, SE.mk 0 15 4, SE.mk 8 10 4, SE.mk 9 9 4]
  | 65 => [SE.mk 0 13 4, SE.mk 0 14 4, SE.mk 0 15 4, SE.mk 2 13 4, SE.mk 7 14 4, SE.mk 7 15 4]
  | 66 => [SE.mk 1 4 2, SE.mk 1 5 2, SE.mk 1 13 4, SE.mk 3 13 4, SE.mk 4 5 2, SE.mk 5 6 4, SE.mk 5 12 4, SE.mk 6 12 4, SE.mk 6 14 4, SE.mk 6 15 4, SE.mk 11 14 4, SE.mk 11 15 4]
  | 67 => [SE.mk 2 7 4, SE.mk 2 10 4, SE.mk 7 7 4, SE.mk 7 8 4, SE.mk 7 9 4, SE.mk 8 10 4, SE.mk 9 9 4]
  | 68 => [SE.mk 0 4 2, SE.mk 0 5 6, SE.mk 0 12 4, SE.mk 3 8 4, SE.mk 4 5 2, SE.mk 5 12 4, SE.mk 8 8 4, SE.mk 9 9 4, SE.mk 9 11 4, SE.mk 10 10 4, SE.mk 10 11 4]
  | 69 => [SE.mk 1 7 4, SE.mk 1 10 4, SE.mk 2 6 4, SE.mk 2 8 4, SE.mk 6 7 4, SE.mk 6 8 4, SE.mk 6 9 4, SE.mk 7 9 4, SE.mk 7 10 4]
  | 70 => [SE.mk 2 7 16, SE.mk 7 7 16]
  | 71 => [SE.mk 1 9 8, SE.mk 6 8 8, SE.mk 6 10 8, SE.mk 8 8 8, SE.mk 9 10 8]
  | 72 => [SE.mk 0 4 4, SE.mk 0 12 8, SE.mk 2 11 8, SE.mk 3 7 8, SE.mk 4 4 4, SE.mk 7 11 8, SE.mk 12 12 8]
  | 73 => [SE.mk 1 4 8, SE.mk 3 11 16, SE.mk 4 4 8, SE.mk 6 12 16, SE.mk 11 11 16, SE.mk 12 12 16]
  | 74 => [SE.mk 2 8 4, SE.mk 7 9 4, SE.mk 7 10 4, SE.mk 8 8 4, SE.mk 9 9 4, SE.mk 10 10 4]
  | 76 => [SE.mk 0 0 36]
  | 77 => [SE.mk 0 0 12, SE.mk 0 1 4, SE.mk 0 2 4, SE.mk 0 6 8, SE.mk 0 7 8, SE.mk 1 2 4, SE.mk 6 7 8]
  | 78 => [SE.mk 1 2 4, SE.mk 1 9 4, SE.mk 2 10 4, SE.mk 6 7 8, SE.mk 6 8 4, SE.mk 6 10 4, SE.mk 7 8 4, SE.mk 7 9 4, SE.mk 8 8 4, SE.mk 9 10 4]
  | 79 => [SE.mk 1 4 4, SE.mk 1 6 8, SE.mk 1 8 4, SE.mk 1 11 4, SE.mk 1 12 4, SE.mk 3 6 4, SE.mk 3 11 4, SE.mk 4 6 4, SE.mk 6 6 8, SE.mk 6 9 4, SE.mk 6 10 4, SE.mk 6 11 4, SE.mk 6 12 12, SE.mk 11 11 4]
  | 80 => [SE.mk 2 3 4, SE.mk 2 12 8, SE.mk 3 3 4, SE.mk 4 7 8, SE.mk 7 11 8, SE.mk 7 12 8, SE.mk 11 11 8]
  | 81 => [SE.mk 3 5 2, SE.mk 3 13 2, SE.mk 4 10 2, SE.mk 4 15 2, SE.mk 5 8 2, SE.mk 5 9 2, SE.mk 5 10 2, SE.mk 5 11 4, SE.mk 8 12 2, SE.mk 8 14 2, SE.mk 8 15 2, SE.mk 9 12 2, SE.mk 9 14 2, SE.mk 9 15 2, SE.mk 10 13 4, SE.mk 11 14 2, SE.mk 11 15 2, SE.mk 12 13 2, SE.mk 12 14 2]
  | 82 => [SE.mk 0 8 12, SE.mk 0 9 12, SE.mk 0 10 12]
  | 83 => [SE.mk 1 6 12, SE.mk 1 9 12, SE.mk 6 6 12, SE.mk 6 8 12, SE.mk 6 10 12]
  | 84 => [SE.mk 8 8 12, SE.mk 9 10 12]
  | 85 => [SE.mk 3 11 4, SE.mk 3 15 4, SE.mk 4 10 4, SE.mk 4 13 4, SE.mk 8 12 4, SE.mk 9 12 4, SE.mk 11 11 4, SE.mk 11 13 4, SE.mk 11 14 4, SE.mk 12 14 4, SE.mk 12 15 4]
  | 86 => [SE.mk 3 4 6, SE.mk 3 13 6, SE.mk 4 14 6, SE.mk 11 12 12, SE.mk 11 14 6, SE.mk 11 15 6, SE.mk 12 13 6, SE.mk 12 15 6]
  | 87 => [SE.mk 0 8 2, SE.mk 0 9 2, SE.mk 0 10 2, SE.mk 0 13 2, SE.mk 0 14 2, SE.mk 0 15 2, SE.mk 1 7 2, SE.mk 1 8 2, SE.mk 1 10 2, SE.mk 1 15 2, SE.mk 2 6 2, SE.mk 2 8 2, SE.mk 6 7 2, SE.mk 6 8 2, SE.mk 6 9 4, SE.mk 6 10 2, SE.mk 6 13 2, SE.mk 6 14 2, SE.mk 7 9 2, SE.mk 7 10 2]
  | 88 => [SE.mk 0 8 2, SE.mk 0 9 2, SE.mk 0 10 2, SE.mk 0 13 2, SE.mk 0 14 2, SE.mk 0 15 2, SE.mk 8 9 2, SE.mk 8 10 2, SE.mk 8 13 2, SE.mk 9 10 2, SE.mk 9 14 2, SE.mk 10 15 2]
  | 89 => [SE.mk 0 1 2, SE.mk 0 5 6, SE.mk 0 6 4, SE.mk 1 5 2, SE.mk 1 8 4, SE.mk 2 9 4, SE.mk 5 6 4, SE.mk 6 9 4, SE.mk 6 10 4, SE.mk 7 8 4, SE.mk 7 10 4]
  | 90 => [SE.mk 0 2 4, SE.mk 0 7 8, SE.mk 0 8 4, SE.mk 0 9 4, SE.mk 0 10 4, SE.mk 2 7 4, SE.mk 7 7 4]
  | 91 => [SE.mk 0 8 4, SE.mk 0 9 4, SE.mk 0 10 4, SE.mk 2 9 4, SE.mk 7 8 4, SE.mk 7 10 4]
  | 92 => [SE.mk 0 2 2, SE.mk 0 7 4, SE.mk 0 13 2, SE.mk 0 14 2, SE.mk 0 15 2, SE.mk 2 9 2, SE.mk 2 10 2, SE.mk 2 14 2, SE.mk 7 8 4, SE.mk 7 9 2, SE.mk 7 10 2, SE.mk 7 13 2, SE.mk 7 15 2]
  | 93 => [SE.mk 0 8 4, SE.mk 0 9 4, SE.mk 0 10 4, SE.mk 2 7 4, SE.mk 2 10 4, SE.mk 7 7 4, SE.mk 7 8 4, SE.mk 7 9 4]
  | 94 => [SE.mk 0 2 8, SE.mk 0 7 16]
  | 95 => [SE.mk 0 0 12, SE.mk 0 4 4, SE.mk 0 12 8, SE.mk 2 2 4, SE.mk 2 3 4, SE.mk 7 7 8, SE.mk 7 11 8]
  | 96 => [SE.mk 0 2 4, SE.mk 0 7 8, SE.mk 0 8 4, SE.mk 0 9 4, SE.mk 0 10 4, SE.mk 2 10 4, SE.mk 7 8 4, SE.mk 7 9 4]
  | 97 => [SE.mk 2 10 8, SE.mk 7 8 8, SE.mk 7 9 8]
  | 98 => [SE.mk 2 14 8, SE.mk 7 13 8, SE.mk 7 15 8]
  | 99 => [SE.mk 1 8 8, SE.mk 1 15 8, SE.mk 6 9 8, SE.mk 6 10 8, SE.mk 6 13 8, SE.mk 6 14 8]
  | 100 => [SE.mk 1 5 4, SE.mk 1 6 4, SE.mk 1 8 4, SE.mk 1 13 4, SE.mk 5 6 8, SE.mk 6 6 4, SE.mk 6 9 4, SE.mk 6 10 4, SE.mk 6 14 4, SE.mk 6 15 4, SE.mk 8 10 4, SE.mk 9 9 4]
  | 101 => [SE.mk 2 2 12, SE.mk 7 7 24]
  | 103 => [SE.mk 0 0 12, SE.mk 0 5 12, SE.mk 2 2 12, SE.mk 7 7 24]
  | 104 => [SE.mk 0 0 12, SE.mk 0 5 12]
  | 105 => [SE.mk 2 5 8, SE.mk 5 7 16]
  | _ => []

def block_4 : LdltMatBlock 106 where
  dim  := 16
  rank := 14
  D    := fun k => match k.val with | 0 => 1592307 | 1 => 1125589 | 2 => 498311 | 3 => 370246 | 4 => 252044 | 5 => 116084 | 6 => 1 | 7 => 1 | 8 => 1 | 9 => 1 | 10 => 1 | 11 => 1 | 12 => 1 | _ => 1
  L    := fun i => match i.val with
    | 0 => (fun k => match k.val with | 0 => (-1617) | 1 => (-2834) | 2 => (-312) | 3 => (-701) | 4 => 869 | 5 => 244 | 6 => 2539 | 7 => (-947) | 8 => 1212 | 9 => (-1068) | 10 => 785 | 11 => 1037 | 12 => 393 | _ => (-5785))
    | 1 => (fun k => match k.val with | 0 => 10000 | _ => 0)
    | 2 => (fun k => match k.val with | 0 => (-241) | 1 => 1867 | 2 => 724 | 3 => 727 | 4 => 10000 | _ => 0)
    | 3 => (fun k => match k.val with | 0 => 5143 | 1 => (-38) | 2 => (-3104) | 3 => 10000 | _ => 0)
    | 4 => (fun k => match k.val with | 0 => (-3010) | 1 => 10000 | _ => 0)
    | 5 => (fun k => match k.val with | 0 => 2743 | 1 => 4801 | 2 => 469 | 3 => 1324 | 4 => (-1554) | 5 => 171 | 6 => (-3941) | 7 => 1701 | 8 => (-1699) | 9 => 1960 | 10 => (-941) | 11 => (-1306) | 12 => (-355) | _ => 10000)
    | 6 => (fun k => match k.val with | 0 => (-555) | 1 => 7792 | 2 => 869 | 3 => 1904 | 4 => (-2375) | 5 => (-771) | 6 => (-3847) | 7 => 10000 | _ => 0)
    | 7 => (fun k => match k.val with | 0 => 763 | 1 => 232 | 2 => 124 | 3 => (-886) | 4 => (-4866) | 5 => (-3589) | 6 => (-3236) | 7 => (-210) | 8 => (-2687) | 9 => (-577) | 10 => (-2797) | 11 => (-3274) | 12 => (-2269) | _ => 4484)
    | 8 => (fun k => match k.val with | 0 => (-1437) | 1 => 1411 | 2 => (-4812) | 3 => (-3377) | 4 => (-5933) | 5 => (-5237) | 6 => (-4837) | 7 => (-1437) | 8 => (-5103) | 9 => 262 | 10 => (-592) | 11 => 1358 | 12 => 10000 | _ => 0)
    | 9 => (fun k => match k.val with | 0 => (-1275) | 1 => 1739 | 2 => (-4115) | 3 => 1283 | 4 => 7097 | 5 => (-4553) | 6 => (-1911) | 7 => (-1071) | 8 => (-780) | 9 => (-815) | 10 => 10000 | _ => 0)
    | 10 => (fun k => match k.val with | 0 => 3033 | 1 => (-2474) | 2 => 10000 | _ => 0)
    | 11 => (fun k => match k.val with | 0 => 89 | 1 => 4561 | 2 => 987 | 3 => (-1462) | 4 => (-2856) | 5 => 10000 | _ => 0)
    | 12 => (fun k => match k.val with | 0 => 5926 | 1 => 2766 | 2 => 1015 | 3 => 1561 | 4 => (-2163) | 5 => (-2220) | 6 => (-7126) | 7 => 1296 | 8 => (-1126) | 9 => 10000 | _ => 0)
    | 13 => (fun k => match k.val with | 0 => (-2656) | 1 => (-159) | 2 => (-5875) | 3 => (-1893) | 4 => (-1710) | 5 => 6629 | 6 => 2070 | 7 => 969 | 8 => 4255 | 9 => 1869 | 10 => 275 | 11 => 10000 | _ => 0)
    | 14 => (fun k => match k.val with | 0 => (-1073) | 1 => (-2003) | 2 => (-1464) | 3 => 3839 | 4 => (-875) | 5 => 4338 | 6 => 10000 | _ => 0)
    | _ => (fun k => match k.val with | 0 => 766 | 1 => (-3260) | 2 => 4699 | 3 => 1338 | 4 => 1444 | 5 => 9407 | 6 => 5345 | 7 => 1661 | 8 => 10000 | _ => 0)
  A    := fun g i j => sparseSymAt (entries_4 g) i.val j.val

set_option maxRecDepth 500000 in
set_option maxHeartbeats 8000000 in
theorem block_4_D_nonneg : ∀ k : Fin 14, 0 ≤ block_4.D k := by
  have h : allFin 14 (fun k => decide (0 ≤ block_4.D k)) = true := by decide
  intro k
  exact of_decide_eq_true ((allFin_true_iff.mp h) k)

def Qlo_4 : Fin 16 → Fin 16 → Int :=
  fun i => match i.val with
    | 0 => (fun j => match j.val with | 0 => 13631355765911 | _ => 0)
    | 1 => (fun j => match j.val with | 0 => (-25747604190000) | 1 => 159230700000000 | _ => 0)
    | 2 => (fun j => match j.val with | 0 => (-3446049407373) | 1 => (-3837459870000) | 2 => 29677224393558 | _ => 0)
    | 3 => (fun j => match j.val with | 0 => (-15233612073001) | 1 => 81892349010000 | 2 => (-481625545391) | 3 => 83944595242135 | _ => 0)
    | 4 => (fun j => match j.val with | 0 => (-24149163398810) | 1 => (-47928440700000) | 2 => 22169822050870 | 3 => (-25077320872010) | 4 => 126985360650700 | _ => 0)
    | 5 => (fun j => match j.val with | 0 => (-23129520217819) | 1 => 43676981010000 | 2 => 5645384891446 | 3 => 26434348973125 | 4 => 40892756605990 | 5 => 39295801939772 | _ => 0)
    | 6 => (fun j => match j.val with | 0 => (-24598178192888) | 1 => (-8837303850000) | 2 => 11427637427565 | 3 => 827043937465 | 4 => 90365923338850 | 5 => 41734930409103 | 6 => 72040235986331 | _ => 0)
    | 7 => (fun j => match j.val with | 0 => (-3661408869643) | 1 => 12149302410000 | 2 => (-12263464331941) | 3 => 2766285566183 | 4 => (-1045573545410) | 5 => 6015650891578 | 6 => 4023640297241 | 7 => 8749096576195 | _ => 0)
    | 8 => (fun j => match j.val with | 0 => (-624264790827) | 1 => (-22881451590000) | 2 => (-14082189679790) | 3 => (-16888493464411) | 4 => 22769377718590 | 5 => 788448952087 | 6 => 13201100645244 | 7 => 8891433424920 | 8 => 33345884357801 | _ => 0)
    | 9 => (fun j => match j.val with | 0 => (-532199727455) | 1 => (-20301914250000) | 2 => 20892048846808 | 3 => 599506979487 | 4 => 25684868899250 | 5 => 625774979279 | 6 => 11660529875003 | 7 => (-8577271497650) | 8 => 6097591074724 | 9 => 30141190003552 | _ => 0)
    | 10 => (fun j => match j.val with | 0 => (-1472118505703) | 1 => 48294671310000 | 2 => (-2755178254833) | 3 => 9476194887801 | 4 => (-42383767924310) | 5 => 2214927730347 | 6 => (-20048470061017) | 7 => 3656736993801 | 8 => (-34847891426693) | 9 => (-31505674038479) | 10 => 71368239386487 | _ => 0)
    | 11 => (fun j => match j.val with | 0 => (-14894670063625) | 1 => 1417153230000 | 2 => 2314858118964 | 3 => (-6405888946641) | 4 => 50911551167770 | 5 => 25867274089059 | 6 => 40135381764728 | 7 => 1176227134341 | 8 => 4692909523400 | 9 => (-4365361454773) | 10 => (-7352897330687) | 11 => 38369002179583 | _ => 0)
    | 12 => (fun j => match j.val with | 0 => (-25180963202322) | 1 => 94360112820000 | 2 => (-1126750137282) | 3 => 52620678970554 | 4 => 2731397781180 | 5 => 42635916936073 | 6 => 22055930035909 | 7 => 11050362272488 | 8 => (-8968011124638) | 9 => (-10652278268935) | 10 => 25974778791830 | 11 => 13674113178527 | 12 => 67696435663761 | _ => 0)
    | 13 => (fun j => match j.val with | 0 => 8563725048430 | 1 => (-42291673920000) | 2 => (-6253959986351) | 3 => (-19665364472318) | 4 => 10940107339920 | 5 => (-13959496447469) | 6 => (-2495552781415) | 7 => (-3675059525267) | 8 => 20806241995207 | 9 => 9666309644920 | 10 => (-41660067507362) | 11 => 5868620469202 | 12 => (-30398724116817) | 13 => 35625680256406 | _ => 0)
    | 14 => (fun j => match j.val with | 0 => 8314604305067 | 1 => (-17085454110000) | 2 => (-5497717889596) | 3 => 7776820723989 | 4 => (-17402825982890) | 5 => (-13542117808628) | 6 => (-14411424269091) | 7 => (-3910689287205) | 8 => (-3344295028724) | 9 => (-774593082602) | 10 => (-6899522778005) | 11 => (-7567595770942) | 12 => (-15523620570374) | 13 => 10207004924295 | 14 => 15251394919922 | _ => 0)
    | _ => (fun j => match j.val with | 0 => 7931781162334 | 1 => 12197071620000 | 2 => (-1449801663190) | 3 => 4098070620030 | 4 => (-40365519957620) | 5 => (-12896024427461) | 6 => (-27997342220120) | 7 => (-5759458374904) | 8 => (-27749022382264) | 9 => (-19325139028059) | 10 => 36193151138706 | 11 => (-5160230897371) | 12 => (-2983161390907) | 13 => (-10733980386200) | 14 => 8933554240814 | _ => 35360584315873)

def Qmat_4 (i j : Fin 16) : Int :=
  if j.val ≤ i.val then Qlo_4 i j else Qlo_4 j i

theorem block_4_Q_symm (i j : Fin 16) : Qmat_4 i j = Qmat_4 j i := by
  unfold Qmat_4
  by_cases h1 : j.val ≤ i.val
  · by_cases h2 : i.val ≤ j.val
    · have hij : i = j := Fin.ext (by omega)
      subst hij; simp
    · simp [h1, h2]
  · have h2 : i.val ≤ j.val := by omega
    simp [h1, h2]

def block_4_QrowOk (r : Fin 16) : Prop :=
  allFin (r.val + 1) (fun j => decide (matBlockQ block_4 r ⟨j.val, Nat.lt_of_lt_of_le j.isLt (Nat.succ_le_of_lt r.isLt)⟩ = Qlo_4 r ⟨j.val, Nat.lt_of_lt_of_le j.isLt (Nat.succ_le_of_lt r.isLt)⟩)) = true

instance block_4_QrowOk_dec (r : Fin 16) : Decidable (block_4_QrowOk r) :=
  inferInstanceAs (Decidable (_ = true))

set_option maxRecDepth 500000 in
set_option maxHeartbeats 16000000 in
theorem block_4_Qchk_0 :
    checkRange block_4_QrowOk 0 12 (by omega) = true := by
  decide

set_option maxRecDepth 500000 in
set_option maxHeartbeats 16000000 in
theorem block_4_Qchk_12 :
    checkRange block_4_QrowOk 12 4 (by omega) = true := by
  decide

theorem block_4_Qrow_all (r : Fin 16) : block_4_QrowOk r := by
  have hrLt := r.isLt
  by_cases h0 : r.val < 12
  · exact checkRange_sound block_4_QrowOk 0 12 (by omega) block_4_Qchk_0 r (by omega) h0
  exact checkRange_sound block_4_QrowOk 12 4 (by omega) block_4_Qchk_12 r (by omega) (by omega)

theorem block_4_Q_eq_lo (i j : Fin 16) (hji : j.val ≤ i.val) : matBlockQ block_4 i j = Qlo_4 i j := by
  have hr := block_4_Qrow_all i
  have hj := of_decide_eq_true ((allFin_true_iff.mp hr) ⟨j.val, by omega⟩)
  have hfin : (⟨j.val, Nat.lt_of_lt_of_le (by omega : j.val < i.val + 1) (Nat.succ_le_of_lt i.isLt)⟩ : Fin 16) = j := Fin.ext rfl
  rwa [hfin] at hj

theorem block_4_Q_eq (i j : Fin 16) : matBlockQ block_4 i j = Qmat_4 i j := by
  unfold Qmat_4
  by_cases hji : j.val ≤ i.val
  · simp only [hji, ↓reduceIte]
    exact block_4_Q_eq_lo i j hji
  · simp only [hji, ↓reduceIte]
    rw [matBlockQ_symm block_4 i j]
    exact block_4_Q_eq_lo j i (by omega)

def fastTrace_4 (g : Fin 106) : Int :=
  sparseSymDot 16 Qmat_4 (entries_4 g)

theorem block_4_trace_eq (g : Fin 106) : matBlockTrace block_4 g = fastTrace_4 g := by
  unfold matBlockTrace fastTrace_4
  have hq : sumInt (fun i : Fin 16 => sumInt (fun j : Fin 16 => matBlockQ block_4 i j * sparseSymAt (entries_4 g) i.val j.val)) =
            sumInt (fun i : Fin 16 => sumInt (fun j : Fin 16 => Qmat_4 i j * sparseSymAt (entries_4 g) i.val j.val)) := by
    apply sumInt_congr; intro i
    apply sumInt_congr; intro j
    rw [block_4_Q_eq i j]
  change sumInt (fun i : Fin 16 => sumInt (fun j : Fin 16 => matBlockQ block_4 i j * sparseSymAt (entries_4 g) i.val j.val)) = _
  rw [hq]
  exact sumInt_sparseSymAt Qmat_4 block_4_Q_symm (entries_4 g)

def entries_5 : Fin 106 → List SE :=
  fun g => match g.val with
  | 2 => [SE.mk 0 1 32]
  | 3 => [SE.mk 0 0 (-48)]
  | 4 => [SE.mk 2 2 (-24), SE.mk 3 4 24]
  | 5 => [SE.mk 2 6 (-8), SE.mk 3 6 (-8), SE.mk 5 5 (-8), SE.mk 5 6 (-8)]
  | 7 => [SE.mk 7 7 (-16), SE.mk 8 9 16]
  | 8 => [SE.mk 0 0 8, SE.mk 0 5 8, SE.mk 0 6 (-8), SE.mk 1 6 (-8), SE.mk 5 6 8]
  | 9 => [SE.mk 5 6 48]
  | 10 => [SE.mk 0 0 (-12)]
  | 11 => [SE.mk 0 1 (-4), SE.mk 0 5 4, SE.mk 0 6 (-4)]
  | 12 => [SE.mk 7 8 (-12), SE.mk 7 9 12, SE.mk 8 9 (-12)]
  | 13 => [SE.mk 1 5 2, SE.mk 1 6 2, SE.mk 2 5 (-2), SE.mk 2 8 (-2), SE.mk 3 6 2, SE.mk 3 9 (-2), SE.mk 4 5 2, SE.mk 4 6 2, SE.mk 4 7 2, SE.mk 5 6 (-2), SE.mk 6 7 (-2), SE.mk 6 8 (-2)]
  | 14 => [SE.mk 0 1 (-2), SE.mk 0 2 (-2), SE.mk 0 4 2, SE.mk 0 5 (-2), SE.mk 1 5 2, SE.mk 1 6 4, SE.mk 2 6 (-2), SE.mk 3 6 (-2), SE.mk 5 6 (-2)]
  | 15 => [SE.mk 2 7 (-4), SE.mk 2 8 (-4), SE.mk 4 7 4, SE.mk 4 8 4, SE.mk 7 9 (-4), SE.mk 8 8 (-4)]
  | 16 => [SE.mk 2 8 (-2), SE.mk 2 9 2, SE.mk 3 5 2, SE.mk 3 6 2, SE.mk 3 7 (-2), SE.mk 3 9 (-2), SE.mk 4 5 2, SE.mk 4 6 2, SE.mk 4 7 2, SE.mk 4 8 (-2), SE.mk 5 7 (-2), SE.mk 5 8 (-2), SE.mk 6 7 (-2), SE.mk 6 8 (-2), SE.mk 7 8 (-2), SE.mk 7 9 2, SE.mk 8 9 (-2)]
  | 17 => [SE.mk 0 2 4, SE.mk 0 3 4, SE.mk 0 5 4, SE.mk 3 5 4, SE.mk 4 5 4, SE.mk 6 6 (-4)]
  | 18 => [SE.mk 1 8 (-2), SE.mk 1 9 (-2), SE.mk 2 7 2, SE.mk 2 8 (-2), SE.mk 3 8 2, SE.mk 3 9 (-2), SE.mk 4 7 2, SE.mk 4 9 2]
  | 19 => [SE.mk 1 6 (-4), SE.mk 2 5 4, SE.mk 2 6 (-4), SE.mk 3 6 (-4), SE.mk 4 5 (-4), SE.mk 5 6 4]
  | 22 => [SE.mk 0 0 8, SE.mk 0 1 (-8)]
  | 23 => [SE.mk 1 2 4, SE.mk 1 3 4, SE.mk 2 3 (-4), SE.mk 2 4 4, SE.mk 2 7 (-4), SE.mk 3 4 (-4), SE.mk 3 9 4, SE.mk 4 8 4]
  | 24 => [SE.mk 0 0 (-4), SE.mk 0 1 8, SE.mk 0 2 (-4), SE.mk 0 4 4, SE.mk 1 1 (-4)]
  | 25 => [SE.mk 1 3 (-2), SE.mk 1 4 (-2), SE.mk 1 6 2, SE.mk 2 3 (-2), SE.mk 2 4 2, SE.mk 2 5 (-2), SE.mk 3 4 (-2), SE.mk 3 5 (-2), SE.mk 3 6 2, SE.mk 4 6 2]
  | 26 => [SE.mk 2 3 20, SE.mk 4 4 (-20)]
  | 27 => [SE.mk 0 5 2, SE.mk 0 6 (-2), SE.mk 0 8 (-2), SE.mk 0 9 (-2), SE.mk 2 6 2, SE.mk 3 5 2, SE.mk 4 5 2, SE.mk 4 6 (-2), SE.mk 5 5 (-4), SE.mk 5 6 4, SE.mk 5 8 2, SE.mk 5 9 2, SE.mk 6 6 (-4)]
  | 28 => [SE.mk 0 7 4, SE.mk 0 9 (-4), SE.mk 2 8 4, SE.mk 3 7 4, SE.mk 4 9 (-4), SE.mk 7 8 4, SE.mk 9 9 (-4)]
  | 29 => [SE.mk 0 0 (-4), SE.mk 0 1 (-4), SE.mk 0 6 4, SE.mk 0 8 (-4), SE.mk 0 9 (-4), SE.mk 1 5 4]
  | 30 => [SE.mk 2 3 (-4), SE.mk 2 4 4, SE.mk 2 7 (-4), SE.mk 3 4 (-4), SE.mk 3 9 4, SE.mk 4 8 4, SE.mk 7 7 (-4), SE.mk 8 9 4]
  | 32 => [SE.mk 0 5 (-4), SE.mk 1 6 4]
  | 33 => [SE.mk 1 6 (-16)]
  | 34 => [SE.mk 1 1 8, SE.mk 1 5 (-8), SE.mk 1 6 (-8)]
  | 35 => [SE.mk 0 1 2, SE.mk 0 3 (-2), SE.mk 0 4 (-2), SE.mk 0 7 (-2), SE.mk 0 9 2, SE.mk 1 1 (-4), SE.mk 1 2 2, SE.mk 1 3 2, SE.mk 1 7 2, SE.mk 1 8 2]
  | 36 => [SE.mk 1 3 (-4), SE.mk 1 4 (-4), SE.mk 1 7 4, SE.mk 1 8 4, SE.mk 2 9 4, SE.mk 3 7 (-4), SE.mk 4 8 (-4)]
  | 37 => [SE.mk 1 6 2, SE.mk 1 7 2, SE.mk 1 8 2, SE.mk 2 2 (-4), SE.mk 2 5 2, SE.mk 2 6 (-2), SE.mk 3 4 4, SE.mk 3 6 (-2), SE.mk 4 5 (-2), SE.mk 5 7 2, SE.mk 5 9 (-2)]
  | 38 => [SE.mk 0 2 (-2), SE.mk 0 3 (-2), SE.mk 0 5 2, SE.mk 0 7 (-2), SE.mk 0 9 2, SE.mk 2 3 (-2), SE.mk 2 4 2, SE.mk 2 6 (-2), SE.mk 3 4 (-2), SE.mk 4 6 2, SE.mk 5 7 (-2), SE.mk 5 8 (-2)]
  | 39 => [SE.mk 2 3 8, SE.mk 2 8 4, SE.mk 3 7 4, SE.mk 4 4 (-8), SE.mk 4 9 (-4)]
  | 40 => [SE.mk 1 8 (-12), SE.mk 1 9 (-12)]
  | 41 => [SE.mk 5 8 12, SE.mk 5 9 12, SE.mk 6 6 (-12)]
  | 42 => [SE.mk 1 1 (-20)]
  | 43 => [SE.mk 2 2 (-4), SE.mk 2 9 (-4), SE.mk 3 4 4, SE.mk 3 8 (-4), SE.mk 4 7 (-4)]
  | 44 => [SE.mk 2 6 4, SE.mk 3 5 4, SE.mk 4 5 4, SE.mk 4 6 (-4), SE.mk 5 5 (-4), SE.mk 6 7 4, SE.mk 6 9 (-4)]
  | 45 => [SE.mk 2 8 (-2), SE.mk 3 9 (-2), SE.mk 4 7 2, SE.mk 7 8 (-2), SE.mk 7 9 2, SE.mk 8 9 (-2)]
  | 46 => [SE.mk 1 3 (-4), SE.mk 1 4 (-4), SE.mk 1 5 4, SE.mk 2 6 4, SE.mk 4 6 (-4)]
  | 47 => [SE.mk 2 3 (-4), SE.mk 3 3 (-4), SE.mk 3 4 (-4)]
  | 49 => [SE.mk 1 8 (-4), SE.mk 1 9 (-4), SE.mk 2 3 4, SE.mk 2 8 4, SE.mk 3 7 4, SE.mk 4 4 (-4), SE.mk 4 9 (-4)]
  | 50 => [SE.mk 5 8 4, SE.mk 5 9 4, SE.mk 6 7 4, SE.mk 6 9 (-4), SE.mk 7 8 8, SE.mk 9 9 (-8)]
  | 51 => [SE.mk 2 8 8, SE.mk 3 7 8, SE.mk 4 9 (-8)]
  | 52 => [SE.mk 7 8 12, SE.mk 9 9 (-12)]
  | 54 => [SE.mk 1 3 (-2), SE.mk 1 4 (-2), SE.mk 1 5 2, SE.mk 1 6 (-4), SE.mk 1 8 (-2), SE.mk 1 9 (-2), SE.mk 2 6 2, SE.mk 4 6 (-2)]
  | 55 => [SE.mk 1 3 (-2), SE.mk 1 4 (-2), SE.mk 1 7 2, SE.mk 1 8 2, SE.mk 2 9 2, SE.mk 3 7 (-2), SE.mk 4 8 (-2)]
  | 56 => [SE.mk 0 2 (-4), SE.mk 0 4 4, SE.mk 0 6 (-4), SE.mk 2 5 4, SE.mk 4 5 (-4)]
  | 57 => [SE.mk 0 2 2, SE.mk 0 3 2, SE.mk 0 5 2, SE.mk 0 7 2, SE.mk 0 9 (-2), SE.mk 1 6 (-4), SE.mk 1 8 (-2), SE.mk 1 9 (-2), SE.mk 3 5 2, SE.mk 4 5 2, SE.mk 6 7 2, SE.mk 6 9 (-2)]
  | 58 => [SE.mk 0 1 (-2), SE.mk 0 3 (-2), SE.mk 0 4 (-2), SE.mk 0 6 2, SE.mk 1 5 2]
  | 59 => [SE.mk 1 2 (-2), SE.mk 1 4 2, SE.mk 1 7 (-2), SE.mk 1 8 (-2), SE.mk 2 3 (-2), SE.mk 2 4 2, SE.mk 3 4 (-2)]
  | 60 => [SE.mk 1 3 (-2), SE.mk 1 4 (-2), SE.mk 1 5 2, SE.mk 1 6 2, SE.mk 1 7 2, SE.mk 1 8 2, SE.mk 2 5 (-2), SE.mk 3 5 (-2), SE.mk 6 8 2, SE.mk 6 9 2]
  | 61 => [SE.mk 0 1 (-2), SE.mk 0 2 (-2), SE.mk 0 4 2, SE.mk 0 7 (-2), SE.mk 0 8 (-2), SE.mk 1 7 2, SE.mk 1 8 2, SE.mk 2 9 (-2), SE.mk 3 8 (-2), SE.mk 4 7 (-2)]
  | 62 => [SE.mk 1 7 4, SE.mk 1 8 4, SE.mk 7 7 4, SE.mk 8 8 4, SE.mk 9 9 4]
  | 63 => [SE.mk 1 1 (-8)]
  | 64 => [SE.mk 2 4 (-4), SE.mk 3 3 (-4)]
  | 65 => [SE.mk 1 8 (-4), SE.mk 1 9 (-4)]
  | 66 => [SE.mk 0 6 (-4), SE.mk 0 8 (-4), SE.mk 0 9 (-4), SE.mk 5 8 4, SE.mk 5 9 4]
  | 67 => [SE.mk 1 1 (-4), SE.mk 1 2 4, SE.mk 1 3 4, SE.mk 2 4 (-4), SE.mk 3 3 (-4)]
  | 68 => [SE.mk 2 2 4, SE.mk 3 3 4, SE.mk 3 5 4, SE.mk 4 4 4, SE.mk 4 5 4]
  | 69 => [SE.mk 0 1 (-4), SE.mk 0 2 4, SE.mk 0 3 4, SE.mk 1 3 (-4), SE.mk 1 4 (-4)]
  | 70 => [SE.mk 1 1 (-16)]
  | 71 => [SE.mk 0 2 (-8), SE.mk 0 4 8, SE.mk 2 2 (-8), SE.mk 3 4 8]
  | 72 => [SE.mk 1 5 8, SE.mk 6 6 8]
  | 73 => [SE.mk 0 6 (-16), SE.mk 5 5 (-16), SE.mk 6 6 16]
  | 74 => [SE.mk 1 3 (-4), SE.mk 1 4 (-4), SE.mk 2 2 4, SE.mk 3 3 4, SE.mk 4 4 4]
  | 77 => [SE.mk 0 1 8]
  | 78 => [SE.mk 0 1 8, SE.mk 0 2 (-4), SE.mk 0 4 4, SE.mk 1 2 4, SE.mk 1 3 4, SE.mk 2 2 (-4), SE.mk 3 4 4]
  | 79 => [SE.mk 0 0 (-8), SE.mk 0 3 (-4), SE.mk 0 4 (-4), SE.mk 0 5 4, SE.mk 0 6 (-4), SE.mk 5 5 (-4)]
  | 80 => [SE.mk 1 5 (-8), SE.mk 1 6 8, SE.mk 5 5 8]
  | 81 => [SE.mk 2 6 (-2), SE.mk 2 8 (-2), SE.mk 2 9 (-2), SE.mk 3 6 (-2), SE.mk 3 8 (-2), SE.mk 3 9 (-2), SE.mk 5 8 2, SE.mk 5 9 2, SE.mk 6 7 (-2), SE.mk 6 8 (-2)]
  | 83 => [SE.mk 0 0 (-12), SE.mk 0 2 (-12), SE.mk 0 4 12]
  | 84 => [SE.mk 2 2 (-12), SE.mk 3 4 12]
  | 85 => [SE.mk 2 6 (-4), SE.mk 3 6 (-4), SE.mk 5 5 (-4), SE.mk 5 7 (-4), SE.mk 5 8 (-4), SE.mk 6 8 4, SE.mk 6 9 4]
  | 86 => [SE.mk 5 6 12, SE.mk 5 8 6, SE.mk 5 9 6, SE.mk 6 7 6, SE.mk 6 9 (-6)]
  | 87 => [SE.mk 0 1 (-2), SE.mk 0 2 2, SE.mk 0 4 (-2), SE.mk 0 7 2, SE.mk 0 8 2, SE.mk 1 3 (-2), SE.mk 1 4 (-2)]
  | 88 => [SE.mk 2 3 (-2), SE.mk 2 4 2, SE.mk 2 7 2, SE.mk 3 4 (-2), SE.mk 3 8 2, SE.mk 4 9 2]
  | 89 => [SE.mk 0 3 (-4), SE.mk 0 4 (-4), SE.mk 1 2 (-4), SE.mk 1 4 4]
  | 90 => [SE.mk 1 1 (-4)]
  | 91 => [SE.mk 1 2 (-4), SE.mk 1 4 4]
  | 92 => [SE.mk 1 3 2, SE.mk 1 4 2, SE.mk 1 7 (-2), SE.mk 1 9 2]
  | 93 => [SE.mk 1 1 (-4), SE.mk 1 2 4, SE.mk 1 3 4]
  | 95 => [SE.mk 1 1 8, SE.mk 1 5 (-8)]
  | 96 => [SE.mk 1 2 4, SE.mk 1 3 4]
  | 97 => [SE.mk 1 2 8, SE.mk 1 3 8]
  | 98 => [SE.mk 1 7 (-8), SE.mk 1 9 8]
  | 99 => [SE.mk 0 3 (-8), SE.mk 0 4 (-8), SE.mk 0 7 8, SE.mk 0 8 8]
  | 100 => [SE.mk 0 0 (-4), SE.mk 0 3 (-4), SE.mk 0 4 (-4), SE.mk 0 8 (-4), SE.mk 0 9 (-4), SE.mk 2 4 (-4), SE.mk 3 3 (-4)]
  | 101 => [SE.mk 1 1 24]
  | 103 => [SE.mk 1 1 24]
  | _ => []

def block_5 : LdltMatBlock 106 where
  dim  := 10
  rank := 10
  D    := fun k => match k.val with | 0 => 895869 | 1 => 552307 | 2 => 319287 | 3 => 229091 | 4 => 200988 | 5 => 1 | 6 => 4 | 7 => 1 | 8 => 1 | _ => 100000000
  L    := fun i => match i.val with
    | 0 => (fun k => match k.val with | 0 => 10000 | _ => 0)
    | 1 => (fun k => match k.val with | 0 => (-761) | 1 => 1900 | 2 => (-4260) | 3 => 6884 | 4 => 3208 | 5 => 497 | 6 => (-629) | 7 => 616 | 8 => 10000 | _ => 0)
    | 2 => (fun k => match k.val with | 0 => 4192 | 1 => 5715 | 2 => 10000 | _ => 0)
    | 3 => (fun k => match k.val with | 0 => 4531 | 1 => 10000 | _ => 0)
    | 4 => (fun k => match k.val with | 0 => 339 | 1 => 963 | 2 => (-970) | 3 => 10000 | _ => 0)
    | 5 => (fun k => match k.val with | 0 => (-4820) | 1 => 725 | 2 => 3089 | 3 => (-3306) | 4 => 10000 | _ => 0)
    | 6 => (fun k => match k.val with | 0 => 8459 | 1 => 781 | 2 => 1377 | 3 => (-1108) | 4 => (-3527) | 5 => 10000 | _ => 0)
    | 7 => (fun k => match k.val with | 0 => 1843 | 1 => 4195 | 2 => (-547) | 3 => (-2043) | 4 => 3121 | 5 => 5883 | 6 => 5000 | _ => 0)
    | 8 => (fun k => match k.val with | 0 => 3445 | 1 => 5476 | 2 => 4665 | 3 => 4605 | 4 => (-1018) | 5 => (-606) | 6 => (-210) | 7 => (-5523) | 8 => (-1667) | _ => 1)
    | _ => (fun k => match k.val with | 0 => 1602 | 1 => 3808 | 2 => (-1655) | 3 => (-958) | 4 => (-4139) | 5 => (-6489) | 6 => (-1496) | 7 => 10000 | _ => 0)
  A    := fun g i j => sparseSymAt (entries_5 g) i.val j.val

set_option maxRecDepth 500000 in
set_option maxHeartbeats 8000000 in
theorem block_5_D_nonneg : ∀ k : Fin 10, 0 ≤ block_5.D k := by
  have h : allFin 10 (fun k => decide (0 ≤ block_5.D k)) = true := by decide
  intro k
  exact of_decide_eq_true ((allFin_true_iff.mp h) k)

def Qlo_5 : Fin 10 → Fin 10 → Int :=
  fun i => match i.val with
    | 0 => (fun j => match j.val with | 0 => 89586900000000 | _ => 0)
    | 1 => (fun j => match j.val with | 0 => (-6817563090000) | 1 => 21231958224706 | _ => 0)
    | 2 => (fun j => match j.val with | 0 => 37554828480000 | 1 => (-10462323087828) | 2 => 65710707294891 | _ => 0)
    | 3 => (fun j => match j.val with | 0 => 40591824390000 | 1 => 7404795163921 | 2 => 48580437834288 | 3 => 73622855631109 | _ => 0)
    | 4 => (fun j => match j.val with | 0 => 3036995910000 | 1 => 17869422910549 | 2 => 1215671213787 | 3 => 6694779256821 | 4 => 23824663689932 | _ => 0)
    | 5 => (fun j => match j.val with | 0 => (-43180885800000) | 1 => 1079252568836 | 2 => (-5950236881235) | 3 => (-15561033605980) | 4 => (-9608662765605) | 5 => 46752785893678 | _ => 0)
    | 6 => (fun j => match j.val with | 0 => 75781558710000 | 1 => (-10841834446831) | 2 => 38629386749637 | 3 => 38650141921501 | 4 => 19589858860 | 5 => (-41105552521066) | 6 => 67827498608515 | _ => 0)
    | 7 => (fun j => match j.val with | 0 => 16510865670000 | 1 => 2680072411896 | 2 => 18416097747339 | 3 => 30650351885077 | 4 => (-1719998760462) | 5 => 1002193923542 | 6 => 13841779121773 | 7 => 15772076284895 | _ => 0)
    | 8 => (fun j => match j.val with | 0 => 30862687050000 | 1 => 3658591198553 | 2 => 45117012310740 | 3 => 44228214822355 | 4 => 13063625107761 | 5 => (-13615885405135) | 6 => 30072573117250 | 7 => 14766874032043 | 8 => 39208919040573 | _ => 0)
    | _ => (fun j => match j.val with | 0 => 14351821380000 | 1 => 975427035977 | 2 => 12751786267536 | 3 => 27534660827278 | 4 => 829769559160 | 5 => (-14618386290757) | 6 => 16232339547921 | 7 => 9608928552744 | 8 => 13832322336301 | _ => 14836218030356)

def Qmat_5 (i j : Fin 10) : Int :=
  if j.val ≤ i.val then Qlo_5 i j else Qlo_5 j i

theorem block_5_Q_symm (i j : Fin 10) : Qmat_5 i j = Qmat_5 j i := by
  unfold Qmat_5
  by_cases h1 : j.val ≤ i.val
  · by_cases h2 : i.val ≤ j.val
    · have hij : i = j := Fin.ext (by omega)
      subst hij; simp
    · simp [h1, h2]
  · have h2 : i.val ≤ j.val := by omega
    simp [h1, h2]

def block_5_QrowOk (r : Fin 10) : Prop :=
  allFin (r.val + 1) (fun j => decide (matBlockQ block_5 r ⟨j.val, Nat.lt_of_lt_of_le j.isLt (Nat.succ_le_of_lt r.isLt)⟩ = Qlo_5 r ⟨j.val, Nat.lt_of_lt_of_le j.isLt (Nat.succ_le_of_lt r.isLt)⟩)) = true

instance block_5_QrowOk_dec (r : Fin 10) : Decidable (block_5_QrowOk r) :=
  inferInstanceAs (Decidable (_ = true))

set_option maxRecDepth 500000 in
set_option maxHeartbeats 16000000 in
theorem block_5_Qchk_0 :
    checkRange block_5_QrowOk 0 10 (by omega) = true := by
  decide

theorem block_5_Qrow_all (r : Fin 10) : block_5_QrowOk r := by
  have hrLt := r.isLt
  exact checkRange_sound block_5_QrowOk 0 10 (by omega) block_5_Qchk_0 r (by omega) (by omega)

theorem block_5_Q_eq_lo (i j : Fin 10) (hji : j.val ≤ i.val) : matBlockQ block_5 i j = Qlo_5 i j := by
  have hr := block_5_Qrow_all i
  have hj := of_decide_eq_true ((allFin_true_iff.mp hr) ⟨j.val, by omega⟩)
  have hfin : (⟨j.val, Nat.lt_of_lt_of_le (by omega : j.val < i.val + 1) (Nat.succ_le_of_lt i.isLt)⟩ : Fin 10) = j := Fin.ext rfl
  rwa [hfin] at hj

theorem block_5_Q_eq (i j : Fin 10) : matBlockQ block_5 i j = Qmat_5 i j := by
  unfold Qmat_5
  by_cases hji : j.val ≤ i.val
  · simp only [hji, ↓reduceIte]
    exact block_5_Q_eq_lo i j hji
  · simp only [hji, ↓reduceIte]
    rw [matBlockQ_symm block_5 i j]
    exact block_5_Q_eq_lo j i (by omega)

def fastTrace_5 (g : Fin 106) : Int :=
  sparseSymDot 10 Qmat_5 (entries_5 g)

theorem block_5_trace_eq (g : Fin 106) : matBlockTrace block_5 g = fastTrace_5 g := by
  unfold matBlockTrace fastTrace_5
  have hq : sumInt (fun i : Fin 10 => sumInt (fun j : Fin 10 => matBlockQ block_5 i j * sparseSymAt (entries_5 g) i.val j.val)) =
            sumInt (fun i : Fin 10 => sumInt (fun j : Fin 10 => Qmat_5 i j * sparseSymAt (entries_5 g) i.val j.val)) := by
    apply sumInt_congr; intro i
    apply sumInt_congr; intro j
    rw [block_5_Q_eq i j]
  change sumInt (fun i : Fin 10 => sumInt (fun j : Fin 10 => matBlockQ block_5 i j * sparseSymAt (entries_5 g) i.val j.val)) = _
  rw [hq]
  exact sumInt_sparseSymAt Qmat_5 block_5_Q_symm (entries_5 g)

def entries_6 : Fin 106 → List SE :=
  fun g => match g.val with
  | 2 => [SE.mk 0 0 16]
  | 4 => [SE.mk 4 5 24]
  | 5 => [SE.mk 1 4 8, SE.mk 1 5 8]
  | 6 => [SE.mk 6 6 96]
  | 7 => [SE.mk 6 8 16, SE.mk 6 9 16, SE.mk 7 7 16]
  | 8 => [SE.mk 0 1 4, SE.mk 1 1 8]
  | 9 => [SE.mk 1 1 24]
  | 11 => [SE.mk 0 1 4]
  | 12 => [SE.mk 7 8 12, SE.mk 7 9 12, SE.mk 8 9 12]
  | 13 => [SE.mk 0 8 2, SE.mk 0 9 2, SE.mk 1 4 2, SE.mk 1 5 2, SE.mk 1 7 4, SE.mk 4 5 4, SE.mk 4 9 2, SE.mk 5 8 2]
  | 14 => [SE.mk 0 1 4, SE.mk 0 4 2, SE.mk 0 5 2, SE.mk 1 4 2, SE.mk 1 5 2]
  | 15 => [SE.mk 2 7 4, SE.mk 2 8 4, SE.mk 2 9 4, SE.mk 4 5 4, SE.mk 4 9 4, SE.mk 5 8 4, SE.mk 7 8 4, SE.mk 7 9 4]
  | 16 => [SE.mk 1 7 4, SE.mk 4 7 2, SE.mk 4 8 2, SE.mk 4 9 4, SE.mk 5 7 2, SE.mk 5 8 4, SE.mk 5 9 2, SE.mk 7 8 2, SE.mk 7 9 2, SE.mk 8 9 4]
  | 17 => [SE.mk 1 4 4, SE.mk 1 5 4, SE.mk 4 5 4]
  | 18 => [SE.mk 0 8 2, SE.mk 0 9 2, SE.mk 3 4 2, SE.mk 3 5 2, SE.mk 3 6 4, SE.mk 3 8 2, SE.mk 3 9 2, SE.mk 4 6 2, SE.mk 5 6 2, SE.mk 6 7 4, SE.mk 6 8 2, SE.mk 6 9 2, SE.mk 7 8 2, SE.mk 7 9 2]
  | 19 => [SE.mk 0 1 4, SE.mk 1 3 4, SE.mk 3 4 4, SE.mk 3 5 4, SE.mk 4 4 4, SE.mk 5 5 4]
  | 20 => [SE.mk 3 6 24, SE.mk 6 6 24]
  | 22 => [SE.mk 0 0 8]
  | 23 => [SE.mk 0 7 4, SE.mk 4 5 12, SE.mk 4 9 4, SE.mk 5 8 4]
  | 24 => [SE.mk 0 4 4, SE.mk 0 5 4]
  | 25 => [SE.mk 0 4 2, SE.mk 0 5 2, SE.mk 1 4 2, SE.mk 1 5 2, SE.mk 4 5 8]
  | 26 => [SE.mk 4 5 20]
  | 27 => [SE.mk 1 4 2, SE.mk 1 5 2, SE.mk 1 7 4, SE.mk 1 8 2, SE.mk 1 9 2, SE.mk 4 9 2, SE.mk 5 8 2]
  | 28 => [SE.mk 4 9 4, SE.mk 5 8 4, SE.mk 7 7 8, SE.mk 7 8 4, SE.mk 7 9 4, SE.mk 8 8 8, SE.mk 9 9 8]
  | 29 => [SE.mk 0 8 4, SE.mk 0 9 4, SE.mk 1 7 4]
  | 30 => [SE.mk 4 6 4, SE.mk 4 7 4, SE.mk 4 9 4, SE.mk 5 6 4, SE.mk 5 7 4, SE.mk 5 8 4, SE.mk 6 8 4, SE.mk 6 9 4]
  | 31 => [SE.mk 0 1 4]
  | 32 => [SE.mk 0 0 8, SE.mk 0 1 4]
  | 33 => [SE.mk 0 0 8, SE.mk 1 1 8]
  | 34 => [SE.mk 0 0 8, SE.mk 0 3 8, SE.mk 1 3 4]
  | 35 => [SE.mk 0 4 2, SE.mk 0 5 2, SE.mk 0 7 4, SE.mk 0 8 2, SE.mk 0 9 2, SE.mk 4 9 2, SE.mk 5 8 2]
  | 36 => [SE.mk 0 7 8, SE.mk 4 5 4, SE.mk 4 9 4, SE.mk 5 8 4, SE.mk 8 9 4]
  | 37 => [SE.mk 0 4 2, SE.mk 0 5 2, SE.mk 1 2 4, SE.mk 2 4 2, SE.mk 2 5 2, SE.mk 2 8 2, SE.mk 2 9 2, SE.mk 4 7 2, SE.mk 4 9 2, SE.mk 5 7 2, SE.mk 5 8 2]
  | 38 => [SE.mk 1 4 2, SE.mk 1 5 2, SE.mk 4 4 4, SE.mk 4 7 2, SE.mk 4 8 2, SE.mk 4 9 2, SE.mk 5 5 4, SE.mk 5 7 2, SE.mk 5 8 2, SE.mk 5 9 2]
  | 39 => [SE.mk 4 5 4, SE.mk 4 7 4, SE.mk 4 9 4, SE.mk 5 7 4, SE.mk 5 8 4, SE.mk 8 8 4, SE.mk 9 9 4]
  | 40 => [SE.mk 0 7 12, SE.mk 8 9 12]
  | 41 => [SE.mk 1 7 12, SE.mk 8 9 12]
  | 42 => [SE.mk 0 10 20]
  | 43 => [SE.mk 2 4 4, SE.mk 2 5 4, SE.mk 2 8 4, SE.mk 2 9 4, SE.mk 2 10 8, SE.mk 4 10 4, SE.mk 5 10 4, SE.mk 7 10 4]
  | 44 => [SE.mk 1 10 8, SE.mk 4 8 4, SE.mk 4 10 4, SE.mk 5 9 4, SE.mk 5 10 4, SE.mk 7 10 4]
  | 45 => [SE.mk 3 6 4, SE.mk 3 7 4, SE.mk 3 10 4, SE.mk 4 8 2, SE.mk 4 10 2, SE.mk 5 9 2, SE.mk 5 10 2, SE.mk 6 8 4, SE.mk 6 9 4, SE.mk 6 10 4, SE.mk 7 10 4, SE.mk 8 10 2, SE.mk 9 10 2]
  | 46 => [SE.mk 0 10 8, SE.mk 1 10 4, SE.mk 4 4 4, SE.mk 4 10 4, SE.mk 5 5 4, SE.mk 5 10 4]
  | 47 => [SE.mk 3 4 4, SE.mk 3 5 4, SE.mk 3 10 4, SE.mk 4 4 4, SE.mk 4 10 8, SE.mk 5 5 4, SE.mk 5 10 8]
  | 48 => [SE.mk 2 6 8, SE.mk 2 10 16, SE.mk 6 6 8, SE.mk 6 10 16, SE.mk 10 10 8]
  | 49 => [SE.mk 0 10 4, SE.mk 4 7 4, SE.mk 4 10 4, SE.mk 5 7 4, SE.mk 5 10 4, SE.mk 8 9 4, SE.mk 8 10 4, SE.mk 9 10 4]
  | 50 => [SE.mk 1 10 4, SE.mk 7 8 4, SE.mk 7 9 4, SE.mk 7 10 8, SE.mk 8 8 4, SE.mk 8 9 4, SE.mk 8 10 4, SE.mk 9 9 4, SE.mk 9 10 4]
  | 51 => [SE.mk 4 10 8, SE.mk 5 10 8, SE.mk 7 7 8, SE.mk 8 10 8, SE.mk 9 10 8, SE.mk 10 10 8]
  | 52 => [SE.mk 7 10 12, SE.mk 8 10 12, SE.mk 9 10 12, SE.mk 10 10 24]
  | 53 => [SE.mk 10 10 120]
  | 54 => [SE.mk 0 4 2, SE.mk 0 5 2, SE.mk 0 7 4, SE.mk 1 8 2, SE.mk 1 9 2, SE.mk 4 9 2, SE.mk 5 8 2]
  | 55 => [SE.mk 0 10 4, SE.mk 2 6 4, SE.mk 2 7 4, SE.mk 2 10 4, SE.mk 4 6 2, SE.mk 4 10 2, SE.mk 5 6 2, SE.mk 5 10 2, SE.mk 6 8 2, SE.mk 6 9 2, SE.mk 6 10 4, SE.mk 8 10 2, SE.mk 9 10 2]
  | 56 => [SE.mk 1 2 4, SE.mk 2 4 4, SE.mk 2 5 4, SE.mk 4 4 4, SE.mk 5 5 4]
  | 57 => [SE.mk 0 8 2, SE.mk 0 9 2, SE.mk 1 8 2, SE.mk 1 9 2, SE.mk 4 7 2, SE.mk 4 8 2, SE.mk 5 7 2, SE.mk 5 9 2, SE.mk 7 8 2, SE.mk 7 9 2]
  | 58 => [SE.mk 0 4 2, SE.mk 0 5 2, SE.mk 1 4 2, SE.mk 1 5 2]
  | 59 => [SE.mk 0 3 4, SE.mk 0 4 2, SE.mk 0 5 2, SE.mk 3 4 2, SE.mk 3 5 2, SE.mk 3 8 2, SE.mk 3 9 2, SE.mk 4 7 2, SE.mk 4 9 2, SE.mk 5 7 2, SE.mk 5 8 2]
  | 60 => [SE.mk 0 6 4, SE.mk 0 8 2, SE.mk 0 9 2, SE.mk 1 6 4, SE.mk 4 6 2, SE.mk 4 7 2, SE.mk 5 6 2, SE.mk 5 7 2, SE.mk 6 8 2, SE.mk 6 9 2]
  | 61 => [SE.mk 0 8 2, SE.mk 0 9 2, SE.mk 2 4 2, SE.mk 2 5 2, SE.mk 2 7 4, SE.mk 2 8 2, SE.mk 2 9 2, SE.mk 4 8 2, SE.mk 5 9 2, SE.mk 7 8 2, SE.mk 7 9 2]
  | 62 => [SE.mk 0 6 4, SE.mk 2 6 4, SE.mk 2 8 4, SE.mk 2 9 4, SE.mk 6 6 8, SE.mk 6 7 8, SE.mk 6 8 4, SE.mk 6 9 4]
  | 63 => [SE.mk 0 7 4, SE.mk 0 8 4, SE.mk 0 9 4]
  | 64 => [SE.mk 2 4 4, SE.mk 2 5 4, SE.mk 2 7 4, SE.mk 4 8 4, SE.mk 5 9 4]
  | 65 => [SE.mk 0 6 4, SE.mk 2 6 4, SE.mk 2 7 8, SE.mk 6 8 4, SE.mk 6 9 4, SE.mk 8 8 4, SE.mk 9 9 4]
  | 66 => [SE.mk 1 6 4, SE.mk 3 6 4, SE.mk 3 7 8, SE.mk 6 8 4, SE.mk 6 9 4, SE.mk 8 8 4, SE.mk 9 9 4]
  | 67 => [SE.mk 0 10 8, SE.mk 2 4 4, SE.mk 2 5 4, SE.mk 2 10 4, SE.mk 4 10 4, SE.mk 5 10 4]
  | 68 => [SE.mk 1 6 4, SE.mk 3 4 4, SE.mk 3 5 4, SE.mk 3 6 4, SE.mk 4 6 4, SE.mk 5 6 4]
  | 69 => [SE.mk 0 4 4, SE.mk 0 5 4, SE.mk 4 5 4]
  | 70 => [SE.mk 0 6 16]
  | 71 => [SE.mk 4 4 8, SE.mk 4 6 8, SE.mk 5 5 8, SE.mk 5 6 8]
  | 72 => [SE.mk 0 6 8, SE.mk 1 6 8]
  | 73 => [SE.mk 1 6 16]
  | 74 => [SE.mk 0 6 4, SE.mk 2 4 4, SE.mk 2 5 4, SE.mk 2 6 4, SE.mk 4 6 4, SE.mk 5 6 4]
  | 75 => [SE.mk 2 6 24, SE.mk 6 6 24]
  | 77 => [SE.mk 0 0 8]
  | 78 => [SE.mk 0 4 4, SE.mk 0 5 4, SE.mk 4 5 8]
  | 79 => [SE.mk 1 4 4, SE.mk 1 5 4]
  | 80 => [SE.mk 0 0 8, SE.mk 0 2 4, SE.mk 1 2 8]
  | 81 => [SE.mk 1 4 2, SE.mk 1 5 2, SE.mk 3 4 2, SE.mk 3 5 2, SE.mk 3 7 4, SE.mk 3 8 2, SE.mk 3 9 2, SE.mk 4 8 2, SE.mk 4 9 2, SE.mk 5 8 2, SE.mk 5 9 2, SE.mk 7 8 2, SE.mk 7 9 2]
  | 82 => [SE.mk 4 4 12, SE.mk 5 5 12]
  | 83 => [SE.mk 4 4 12, SE.mk 5 5 12]
  | 84 => [SE.mk 4 6 12, SE.mk 5 6 12, SE.mk 6 6 24]
  | 85 => [SE.mk 1 6 8, SE.mk 4 8 4, SE.mk 5 9 4, SE.mk 6 8 4, SE.mk 6 9 4, SE.mk 7 7 8]
  | 86 => [SE.mk 1 8 6, SE.mk 1 9 6, SE.mk 7 8 6, SE.mk 7 9 6]
  | 87 => [SE.mk 0 8 2, SE.mk 0 9 2, SE.mk 4 4 4, SE.mk 4 7 2, SE.mk 4 8 2, SE.mk 5 5 4, SE.mk 5 7 2, SE.mk 5 9 2]
  | 88 => [SE.mk 2 4 2, SE.mk 2 5 2, SE.mk 2 6 4, SE.mk 2 8 2, SE.mk 2 9 2, SE.mk 4 6 4, SE.mk 4 8 2, SE.mk 5 6 4, SE.mk 5 9 2, SE.mk 6 7 4]
  | 89 => [SE.mk 0 3 4, SE.mk 3 4 4, SE.mk 3 5 4, SE.mk 4 4 4, SE.mk 5 5 4]
  | 90 => [SE.mk 0 4 4, SE.mk 0 5 4]
  | 91 => [SE.mk 0 2 4, SE.mk 2 4 4, SE.mk 2 5 4, SE.mk 4 4 4, SE.mk 5 5 4]
  | 92 => [SE.mk 0 2 4, SE.mk 0 8 2, SE.mk 0 9 2, SE.mk 2 4 2, SE.mk 2 5 2, SE.mk 2 8 2, SE.mk 2 9 2, SE.mk 4 7 2, SE.mk 5 7 2]
  | 93 => [SE.mk 0 6 8, SE.mk 4 4 4, SE.mk 4 6 4, SE.mk 5 5 4, SE.mk 5 6 4]
  | 94 => [SE.mk 0 0 8]
  | 95 => [SE.mk 0 2 8, SE.mk 1 2 4]
  | 96 => [SE.mk 0 4 4, SE.mk 0 5 4, SE.mk 4 5 4]
  | 97 => [SE.mk 0 6 8, SE.mk 4 6 8, SE.mk 5 6 8, SE.mk 6 6 8]
  | 98 => [SE.mk 0 2 8, SE.mk 2 8 8, SE.mk 2 9 8, SE.mk 7 7 8]
  | 99 => [SE.mk 4 8 8, SE.mk 5 9 8, SE.mk 7 7 8]
  | 100 => [SE.mk 3 4 4, SE.mk 3 5 4, SE.mk 3 7 4, SE.mk 4 8 4, SE.mk 5 9 4]
  | 101 => [SE.mk 0 2 12]
  | 102 => [SE.mk 2 2 48]
  | 103 => [SE.mk 0 3 12]
  | 104 => [SE.mk 2 2 24, SE.mk 2 3 12]
  | 105 => [SE.mk 0 0 8, SE.mk 2 2 8, SE.mk 2 3 16, SE.mk 3 3 8]
  | _ => []

def block_6 : LdltMatBlock 106 where
  dim  := 11
  rank := 8
  D    := fun k => match k.val with | 0 => 2604499 | 1 => 219587 | 2 => 1 | 3 => 1 | 4 => 1 | 5 => 1 | 6 => 1 | _ => 1
  L    := fun i => match i.val with
    | 0 => (fun k => match k.val with | 0 => 124 | 2 => (-335) | 3 => (-355) | 4 => (-108) | 5 => 57 | 6 => (-50) | 7 => (-269) | _ => 0)
    | 1 => (fun k => match k.val with | 0 => (-6254) | 2 => 6485 | 3 => 10000 | _ => 0)
    | 2 => (fun k => match k.val with | 0 => (-1692) | 2 => (-2633) | 3 => 4196 | 4 => (-6074) | 5 => 10000 | _ => 0)
    | 3 => (fun k => match k.val with | 0 => 10000 | _ => 0)
    | 4 => (fun k => match k.val with | 0 => 93 | 1 => 10000 | _ => 0)
    | 5 => (fun k => match k.val with | 0 => 93 | 1 => (-10000) | 2 => (-9160) | 3 => (-3942) | 4 => (-4177) | 5 => (-3450) | 6 => 10000 | _ => 0)
    | 6 => (fun k => match k.val with | 0 => 376 | 2 => 1209 | 3 => (-1932) | 4 => 2791 | 5 => (-4596) | 6 => (-15) | 7 => (-36) | _ => 0)
    | 7 => (fun k => match k.val with | 0 => (-951) | 2 => 1377 | 3 => (-1738) | 4 => 2035 | 5 => (-2656) | 6 => (-4232) | 7 => 10000 | _ => 0)
    | 8 => (fun k => match k.val with | 0 => (-1950) | 1 => (-8239) | 2 => 1679 | 3 => 782 | 4 => 10000 | _ => 0)
    | 9 => (fun k => match k.val with | 0 => (-1950) | 1 => 8239 | 2 => 10000 | _ => 0)
    | _ => (fun k => match k.val with | 0 => 1319 | 2 => 1426 | 3 => (-2264) | 4 => 3286 | 5 => (-5409) | 6 => 12 | 7 => 38 | _ => 0)
  A    := fun g i j => sparseSymAt (entries_6 g) i.val j.val

set_option maxRecDepth 500000 in
set_option maxHeartbeats 8000000 in
theorem block_6_D_nonneg : ∀ k : Fin 8, 0 ≤ block_6.D k := by
  have h : allFin 8 (fun k => decide (0 ≤ block_6.D k)) = true := by decide
  intro k
  exact of_decide_eq_true ((allFin_true_iff.mp h) k)

def Qlo_6 : Fin 11 → Fin 11 → Int :=
  fun i => match i.val with
    | 0 => (fun j => match j.val with | 0 => 40047104648 | _ => 0)
    | 1 => (fun j => match j.val with | 0 => (-2019784278979) | 1 => 101868650864709 | _ => 0)
    | 2 => (fun j => match j.val with | 0 => (-546444107725) | 1 => 27560229059227 | 2 => 7456487857717 | _ => 0)
    | 3 => (fun j => match j.val with | 0 => 3229578760000 | 1 => (-162885367460000) | 2 => (-44068123080000) | 3 => 260449900000000 | _ => 0)
    | 4 => (fun j => match j.val with | 0 => 30035082468 | 1 => (-1514833917378) | 2 => (-409833544644) | 3 => 2422184070000 | 4 => 21981226311851 | _ => 0)
    | 5 => (fun j => match j.val with | 0 => 30039304944 | 1 => (-1514932739978) | 2 => (-409835095898) | 3 => 2422184070000 | 4 => (-21936173688149) | 5 => 21981455106644 | _ => 0)
    | 6 => (fun j => match j.val with | 0 => 121431889255 | 1 => (-6124501296131) | 2 => (-1657035630311) | 3 => 9792916240000 | 4 => 91074121032 | 5 => 91074710729 | 6 => 368247759347 | _ => 0)
    | 7 => (fun j => match j.val with | 0 => (-307135633953) | 1 => 15490389995291 | 2 => 4190828666029 | 3 => (-24768785490000) | 4 => (-230349705057) | 5 => (-230397124176) | 6 => (-931283721674) | 7 => 2355645522257 | _ => 0)
    | 8 => (fun j => match j.val with | 0 => (-629769778275) | 1 => 31762665363015 | 2 => 8593222121065 | 3 => (-50787730500000) | 4 => (-18564098823650) | 5 => 17619386804066 | 6 => (-1909590237713) | 7 => 4829934473417 | 8 => 24809522595092 | _ => 0)
    | 9 => (fun j => match j.val with | 0 => (-629771208200) | 1 => 31762711504700 | 2 => 8593257670600 | 3 => (-50787730500000) | 4 => 17619447036350 | 5 => (-18564190423650) | 6 => (-1909606576800) | 7 => 4829926940550 | 8 => (-5002187479527) | 9 => 24809519164527 | _ => 0)
    | _ => (fun j => match j.val with | 0 => 425981090431 | 1 => (-21484593360364) | 2 => (-5812672737818) | 3 => 34353341810000 | 4 => 319486078833 | 5 => 319486996789 | 6 => 1291725779580 | 7 => (-3266975525167) | 8 => (-6698868169144) | 9 => (-6698887392950) | _ => 4531253000576)

def Qmat_6 (i j : Fin 11) : Int :=
  if j.val ≤ i.val then Qlo_6 i j else Qlo_6 j i

theorem block_6_Q_symm (i j : Fin 11) : Qmat_6 i j = Qmat_6 j i := by
  unfold Qmat_6
  by_cases h1 : j.val ≤ i.val
  · by_cases h2 : i.val ≤ j.val
    · have hij : i = j := Fin.ext (by omega)
      subst hij; simp
    · simp [h1, h2]
  · have h2 : i.val ≤ j.val := by omega
    simp [h1, h2]

def block_6_QrowOk (r : Fin 11) : Prop :=
  allFin (r.val + 1) (fun j => decide (matBlockQ block_6 r ⟨j.val, Nat.lt_of_lt_of_le j.isLt (Nat.succ_le_of_lt r.isLt)⟩ = Qlo_6 r ⟨j.val, Nat.lt_of_lt_of_le j.isLt (Nat.succ_le_of_lt r.isLt)⟩)) = true

instance block_6_QrowOk_dec (r : Fin 11) : Decidable (block_6_QrowOk r) :=
  inferInstanceAs (Decidable (_ = true))

set_option maxRecDepth 500000 in
set_option maxHeartbeats 16000000 in
theorem block_6_Qchk_0 :
    checkRange block_6_QrowOk 0 11 (by omega) = true := by
  decide

theorem block_6_Qrow_all (r : Fin 11) : block_6_QrowOk r := by
  have hrLt := r.isLt
  exact checkRange_sound block_6_QrowOk 0 11 (by omega) block_6_Qchk_0 r (by omega) (by omega)

theorem block_6_Q_eq_lo (i j : Fin 11) (hji : j.val ≤ i.val) : matBlockQ block_6 i j = Qlo_6 i j := by
  have hr := block_6_Qrow_all i
  have hj := of_decide_eq_true ((allFin_true_iff.mp hr) ⟨j.val, by omega⟩)
  have hfin : (⟨j.val, Nat.lt_of_lt_of_le (by omega : j.val < i.val + 1) (Nat.succ_le_of_lt i.isLt)⟩ : Fin 11) = j := Fin.ext rfl
  rwa [hfin] at hj

theorem block_6_Q_eq (i j : Fin 11) : matBlockQ block_6 i j = Qmat_6 i j := by
  unfold Qmat_6
  by_cases hji : j.val ≤ i.val
  · simp only [hji, ↓reduceIte]
    exact block_6_Q_eq_lo i j hji
  · simp only [hji, ↓reduceIte]
    rw [matBlockQ_symm block_6 i j]
    exact block_6_Q_eq_lo j i (by omega)

def fastTrace_6 (g : Fin 106) : Int :=
  sparseSymDot 11 Qmat_6 (entries_6 g)

theorem block_6_trace_eq (g : Fin 106) : matBlockTrace block_6 g = fastTrace_6 g := by
  unfold matBlockTrace fastTrace_6
  have hq : sumInt (fun i : Fin 11 => sumInt (fun j : Fin 11 => matBlockQ block_6 i j * sparseSymAt (entries_6 g) i.val j.val)) =
            sumInt (fun i : Fin 11 => sumInt (fun j : Fin 11 => Qmat_6 i j * sparseSymAt (entries_6 g) i.val j.val)) := by
    apply sumInt_congr; intro i
    apply sumInt_congr; intro j
    rw [block_6_Q_eq i j]
  change sumInt (fun i : Fin 11 => sumInt (fun j : Fin 11 => matBlockQ block_6 i j * sparseSymAt (entries_6 g) i.val j.val)) = _
  rw [hq]
  exact sumInt_sparseSymAt Qmat_6 block_6_Q_symm (entries_6 g)

def entries_7 : Fin 106 → List SE :=
  fun g => match g.val with
  | 4 => [SE.mk 0 1 24]
  | 6 => [SE.mk 2 2 (-96)]
  | 7 => [SE.mk 2 4 (-16), SE.mk 2 5 (-16), SE.mk 3 3 (-16)]
  | 12 => [SE.mk 3 4 (-12), SE.mk 3 5 12, SE.mk 4 5 (-12)]
  | 13 => [SE.mk 0 1 (-4), SE.mk 0 5 2, SE.mk 1 4 (-2)]
  | 15 => [SE.mk 0 1 (-4), SE.mk 0 5 4, SE.mk 1 4 (-4), SE.mk 3 4 4, SE.mk 3 5 (-4)]
  | 16 => [SE.mk 0 3 2, SE.mk 0 4 2, SE.mk 1 3 2, SE.mk 1 5 (-2), SE.mk 3 4 (-2), SE.mk 3 5 2, SE.mk 4 5 (-4)]
  | 17 => [SE.mk 0 1 (-4)]
  | 18 => [SE.mk 0 2 (-2), SE.mk 1 2 2, SE.mk 2 4 (-2), SE.mk 2 5 (-2), SE.mk 3 4 (-2), SE.mk 3 5 2]
  | 19 => [SE.mk 0 0 4, SE.mk 1 1 4]
  | 20 => [SE.mk 2 2 24]
  | 23 => [SE.mk 0 1 4, SE.mk 0 5 4, SE.mk 1 4 (-4)]
  | 26 => [SE.mk 0 1 (-20)]
  | 27 => [SE.mk 0 5 (-2), SE.mk 1 4 2]
  | 28 => [SE.mk 0 5 (-4), SE.mk 1 4 4, SE.mk 3 3 (-8), SE.mk 3 4 (-4), SE.mk 3 5 4, SE.mk 4 4 (-8), SE.mk 5 5 (-8)]
  | 30 => [SE.mk 0 2 4, SE.mk 0 3 4, SE.mk 0 5 4, SE.mk 1 2 (-4), SE.mk 1 3 4, SE.mk 1 4 (-4), SE.mk 2 4 (-4), SE.mk 2 5 (-4)]
  | 35 => [SE.mk 0 5 2, SE.mk 1 4 (-2)]
  | 36 => [SE.mk 0 1 4, SE.mk 0 5 (-4), SE.mk 1 4 4, SE.mk 4 5 (-4)]
  | 37 => [SE.mk 0 3 (-2), SE.mk 0 5 2, SE.mk 1 3 (-2), SE.mk 1 4 (-2)]
  | 38 => [SE.mk 0 0 (-4), SE.mk 0 3 2, SE.mk 0 4 2, SE.mk 0 5 2, SE.mk 1 1 (-4), SE.mk 1 3 2, SE.mk 1 4 (-2), SE.mk 1 5 (-2)]
  | 39 => [SE.mk 0 1 (-4), SE.mk 0 3 4, SE.mk 0 5 (-4), SE.mk 1 3 4, SE.mk 1 4 4, SE.mk 4 4 (-4), SE.mk 5 5 (-4)]
  | 40 => [SE.mk 4 5 12]
  | 41 => [SE.mk 4 5 12]
  | 43 => [SE.mk 0 6 4, SE.mk 1 6 4, SE.mk 3 6 (-4)]
  | 44 => [SE.mk 0 4 4, SE.mk 0 6 (-4), SE.mk 1 5 (-4), SE.mk 1 6 (-4), SE.mk 3 6 4]
  | 45 => [SE.mk 0 4 2, SE.mk 0 6 (-2), SE.mk 1 5 (-2), SE.mk 1 6 (-2), SE.mk 3 6 4, SE.mk 4 6 (-2), SE.mk 5 6 2]
  | 46 => [SE.mk 0 0 (-4), SE.mk 0 6 (-4), SE.mk 1 1 (-4), SE.mk 1 6 (-4)]
  | 47 => [SE.mk 0 0 (-4), SE.mk 1 1 (-4)]
  | 48 => [SE.mk 2 2 (-8), SE.mk 6 6 8]
  | 49 => [SE.mk 0 3 4, SE.mk 0 6 (-4), SE.mk 1 3 4, SE.mk 1 6 (-4), SE.mk 4 5 4, SE.mk 4 6 4, SE.mk 5 6 (-4)]
  | 50 => [SE.mk 3 4 (-4), SE.mk 3 5 4, SE.mk 3 6 8, SE.mk 4 4 (-4), SE.mk 4 5 4, SE.mk 4 6 4, SE.mk 5 5 (-4), SE.mk 5 6 (-4)]
  | 51 => [SE.mk 0 6 (-8), SE.mk 1 6 (-8), SE.mk 3 3 (-8), SE.mk 4 6 8, SE.mk 5 6 (-8), SE.mk 6 6 (-8)]
  | 52 => [SE.mk 3 6 12, SE.mk 4 6 12, SE.mk 5 6 (-12), SE.mk 6 6 (-24)]
  | 53 => [SE.mk 6 6 (-120)]
  | 54 => [SE.mk 0 5 (-2), SE.mk 1 4 2]
  | 55 => [SE.mk 0 2 2, SE.mk 0 6 (-2), SE.mk 1 2 (-2), SE.mk 1 6 (-2), SE.mk 2 4 2, SE.mk 2 5 2, SE.mk 4 6 (-2), SE.mk 5 6 2]
  | 56 => [SE.mk 0 0 4, SE.mk 1 1 4]
  | 57 => [SE.mk 0 3 2, SE.mk 0 4 2, SE.mk 1 3 2, SE.mk 1 5 (-2), SE.mk 3 4 (-2), SE.mk 3 5 2]
  | 59 => [SE.mk 0 3 (-2), SE.mk 0 5 (-2), SE.mk 1 3 (-2), SE.mk 1 4 2]
  | 60 => [SE.mk 0 2 2, SE.mk 0 3 2, SE.mk 1 2 (-2), SE.mk 1 3 2, SE.mk 2 4 (-2), SE.mk 2 5 (-2)]
  | 61 => [SE.mk 0 4 (-2), SE.mk 1 5 2, SE.mk 3 4 2, SE.mk 3 5 (-2)]
  | 62 => [SE.mk 2 2 (-8), SE.mk 2 4 (-4), SE.mk 2 5 (-4)]
  | 64 => [SE.mk 0 4 (-4), SE.mk 1 5 4]
  | 65 => [SE.mk 2 4 4, SE.mk 2 5 4, SE.mk 4 4 4, SE.mk 5 5 4]
  | 66 => [SE.mk 2 4 4, SE.mk 2 5 4, SE.mk 4 4 4, SE.mk 5 5 4]
  | 67 => [SE.mk 0 6 4, SE.mk 1 6 4]
  | 68 => [SE.mk 0 2 (-4), SE.mk 1 2 4]
  | 69 => [SE.mk 0 1 (-4)]
  | 71 => [SE.mk 0 0 (-8), SE.mk 0 2 8, SE.mk 1 1 (-8), SE.mk 1 2 (-8)]
  | 74 => [SE.mk 0 2 (-4), SE.mk 1 2 4]
  | 75 => [SE.mk 2 2 24]
  | 78 => [SE.mk 0 1 8]
  | 81 => [SE.mk 0 4 (-2), SE.mk 0 5 (-2), SE.mk 1 4 2, SE.mk 1 5 2, SE.mk 3 4 2, SE.mk 3 5 (-2)]
  | 82 => [SE.mk 0 0 (-12), SE.mk 1 1 (-12)]
  | 83 => [SE.mk 0 0 (-12), SE.mk 1 1 (-12)]
  | 84 => [SE.mk 0 2 12, SE.mk 1 2 (-12), SE.mk 2 2 (-24)]
  | 85 => [SE.mk 0 4 4, SE.mk 1 5 (-4), SE.mk 2 4 (-4), SE.mk 2 5 (-4), SE.mk 3 3 (-8)]
  | 86 => [SE.mk 3 4 (-6), SE.mk 3 5 6]
  | 87 => [SE.mk 0 0 (-4), SE.mk 0 3 2, SE.mk 0 4 2, SE.mk 1 1 (-4), SE.mk 1 3 2, SE.mk 1 5 (-2)]
  | 88 => [SE.mk 0 4 2, SE.mk 1 5 (-2)]
  | 89 => [SE.mk 0 0 4, SE.mk 1 1 4]
  | 91 => [SE.mk 0 0 4, SE.mk 1 1 4]
  | 92 => [SE.mk 0 3 (-2), SE.mk 1 3 (-2)]
  | 93 => [SE.mk 0 0 (-4), SE.mk 0 2 4, SE.mk 1 1 (-4), SE.mk 1 2 (-4)]
  | 96 => [SE.mk 0 1 4]
  | 97 => [SE.mk 0 2 8, SE.mk 1 2 (-8), SE.mk 2 2 (-8)]
  | 98 => [SE.mk 3 3 8]
  | 99 => [SE.mk 0 4 8, SE.mk 1 5 (-8), SE.mk 3 3 (-8)]
  | 100 => [SE.mk 0 4 (-4), SE.mk 1 5 4]
  | _ => []

def block_7 : LdltMatBlock 106 where
  dim  := 7
  rank := 7
  D    := fun k => match k.val with | 0 => 1384404 | 1 => 146228 | 2 => 1 | 3 => 1 | 4 => 1 | 5 => 100000000 | _ => 100000000
  L    := fun i => match i.val with
    | 0 => (fun k => match k.val with | 0 => (-6094) | 1 => (-2288) | 2 => (-1727) | 3 => 10000 | _ => 0)
    | 1 => (fun k => match k.val with | 0 => (-6094) | 1 => (-2288) | 2 => 4015 | 3 => 2017 | 4 => 10000 | _ => 0)
    | 2 => (fun k => match k.val with | 2 => 6444 | 3 => (-3114) | 4 => 3901 | 6 => 1 | _ => 0)
    | 3 => (fun k => match k.val with | 0 => 10000 | _ => 0)
    | 4 => (fun k => match k.val with | 0 => 5083 | 1 => (-10000) | 2 => 10000 | _ => 0)
    | 5 => (fun k => match k.val with | 0 => (-5083) | 1 => 10000 | _ => 0)
    | _ => (fun k => match k.val with | 0 => (-7443) | 1 => (-3317) | 2 => 1659 | 3 => 4421 | 4 => 3679 | 5 => 1 | _ => 0)
  A    := fun g i j => sparseSymAt (entries_7 g) i.val j.val

set_option maxRecDepth 500000 in
set_option maxHeartbeats 8000000 in
theorem block_7_D_nonneg : ∀ k : Fin 7, 0 ≤ block_7.D k := by
  have h : allFin 7 (fun k => decide (0 ≤ block_7.D k)) = true := by decide
  intro k
  exact of_decide_eq_true ((allFin_true_iff.mp h) k)

def Qlo_7 : Fin 7 → Fin 7 → Int :=
  fun i => match i.val with
    | 0 => (fun j => match j.val with | 0 => 52177982679505 | _ => 0)
    | 1 => (fun j => match j.val with | 0 => 52177892933071 | 1 => 52177999885490 | _ => 0)
    | 2 => (fun j => match j.val with | 0 => (-42268788) | 1 => 58601722 | 2 => 166439933 | _ => 0)
    | 3 => (fun j => match j.val with | 0 => (-84365579760000) | 1 => (-84365579760000) | 3 => 138440400000000 | _ => 0)
    | 4 => (fun j => match j.val with | 0 => (-39537344822008) | 1 => (-39537287402008) | 2 => 64440000 | 3 => 70369255320000 | 4 => 50391592479156 | _ => 0)
    | 5 => (fun j => match j.val with | 0 => 39537327552008 | 1 => 39537327552008 | 3 => (-70369255320000) | 4 => (-50391492479156) | 5 => 50391492479156 | _ => 0)
    | _ => (fun j => match j.val with | 0 => 63903109935763 | 1 => 63903120958898 | 2 => 11275381 | 3 => (-103041189720000) | 4 => (-47525437384676) | 5 => 47525453974676 | _ => 78302565302651)

def Qmat_7 (i j : Fin 7) : Int :=
  if j.val ≤ i.val then Qlo_7 i j else Qlo_7 j i

theorem block_7_Q_symm (i j : Fin 7) : Qmat_7 i j = Qmat_7 j i := by
  unfold Qmat_7
  by_cases h1 : j.val ≤ i.val
  · by_cases h2 : i.val ≤ j.val
    · have hij : i = j := Fin.ext (by omega)
      subst hij; simp
    · simp [h1, h2]
  · have h2 : i.val ≤ j.val := by omega
    simp [h1, h2]

def block_7_QrowOk (r : Fin 7) : Prop :=
  allFin (r.val + 1) (fun j => decide (matBlockQ block_7 r ⟨j.val, Nat.lt_of_lt_of_le j.isLt (Nat.succ_le_of_lt r.isLt)⟩ = Qlo_7 r ⟨j.val, Nat.lt_of_lt_of_le j.isLt (Nat.succ_le_of_lt r.isLt)⟩)) = true

instance block_7_QrowOk_dec (r : Fin 7) : Decidable (block_7_QrowOk r) :=
  inferInstanceAs (Decidable (_ = true))

set_option maxRecDepth 500000 in
set_option maxHeartbeats 16000000 in
theorem block_7_Qchk_0 :
    checkRange block_7_QrowOk 0 7 (by omega) = true := by
  decide

theorem block_7_Qrow_all (r : Fin 7) : block_7_QrowOk r := by
  have hrLt := r.isLt
  exact checkRange_sound block_7_QrowOk 0 7 (by omega) block_7_Qchk_0 r (by omega) (by omega)

theorem block_7_Q_eq_lo (i j : Fin 7) (hji : j.val ≤ i.val) : matBlockQ block_7 i j = Qlo_7 i j := by
  have hr := block_7_Qrow_all i
  have hj := of_decide_eq_true ((allFin_true_iff.mp hr) ⟨j.val, by omega⟩)
  have hfin : (⟨j.val, Nat.lt_of_lt_of_le (by omega : j.val < i.val + 1) (Nat.succ_le_of_lt i.isLt)⟩ : Fin 7) = j := Fin.ext rfl
  rwa [hfin] at hj

theorem block_7_Q_eq (i j : Fin 7) : matBlockQ block_7 i j = Qmat_7 i j := by
  unfold Qmat_7
  by_cases hji : j.val ≤ i.val
  · simp only [hji, ↓reduceIte]
    exact block_7_Q_eq_lo i j hji
  · simp only [hji, ↓reduceIte]
    rw [matBlockQ_symm block_7 i j]
    exact block_7_Q_eq_lo j i (by omega)

def fastTrace_7 (g : Fin 106) : Int :=
  sparseSymDot 7 Qmat_7 (entries_7 g)

theorem block_7_trace_eq (g : Fin 106) : matBlockTrace block_7 g = fastTrace_7 g := by
  unfold matBlockTrace fastTrace_7
  have hq : sumInt (fun i : Fin 7 => sumInt (fun j : Fin 7 => matBlockQ block_7 i j * sparseSymAt (entries_7 g) i.val j.val)) =
            sumInt (fun i : Fin 7 => sumInt (fun j : Fin 7 => Qmat_7 i j * sparseSymAt (entries_7 g) i.val j.val)) := by
    apply sumInt_congr; intro i
    apply sumInt_congr; intro j
    rw [block_7_Q_eq i j]
  change sumInt (fun i : Fin 7 => sumInt (fun j : Fin 7 => matBlockQ block_7 i j * sparseSymAt (entries_7 g) i.val j.val)) = _
  rw [hq]
  exact sumInt_sparseSymAt Qmat_7 block_7_Q_symm (entries_7 g)

def certBlocks : List (LdltMatBlock 106) := [block_0, block_1, block_2, block_3, block_4, block_5, block_6, block_7]

theorem certBlocks_D_nonneg : ∀ b ∈ certBlocks, ∀ k : Fin b.rank, 0 ≤ b.D k := by
  intro b hb
  simp only [certBlocks, List.mem_cons, List.not_mem_nil, or_false] at hb

  rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl

  · exact block_0_D_nonneg

  · exact block_1_D_nonneg

  · exact block_2_D_nonneg

  · exact block_3_D_nonneg

  · exact block_4_D_nonneg

  · exact block_5_D_nonneg

  · exact block_6_D_nonneg

  · exact block_7_D_nonneg

def fastTotalTrace (g : Fin 106) : Int :=
  (fastTrace_0 g + (fastTrace_1 g + (fastTrace_2 g + (fastTrace_3 g + (fastTrace_4 g + (fastTrace_5 g + (fastTrace_6 g + (fastTrace_7 g + 0))))))))

theorem sumMatBlockTrace_eq (g : Fin 106) : sumMatBlockTrace certBlocks g = fastTotalTrace g := by
  simp only [certBlocks, sumMatBlockTrace, fastTotalTrace, block_0_trace_eq, block_1_trace_eq, block_2_trace_eq, block_3_trace_eq, block_4_trace_eq, block_5_trace_eq, block_6_trace_eq, block_7_trace_eq]

def slackOk (x : Fin 106) : Prop :=
  fastTotalTrace x ≤ 2792508594871 * 768 - certObj x

instance slackOk_dec (x : Fin 106) : Decidable (slackOk x) :=
  inferInstanceAs (Decidable (_ ≤ _))

set_option maxRecDepth 500000 in
set_option maxHeartbeats 16000000 in
theorem slack_chk_0 :
    checkRange slackOk 0 25 (by omega) = true := by
  decide

set_option maxRecDepth 500000 in
set_option maxHeartbeats 16000000 in
theorem slack_chk_25 :
    checkRange slackOk 25 25 (by omega) = true := by
  decide

set_option maxRecDepth 500000 in
set_option maxHeartbeats 16000000 in
theorem slack_chk_50 :
    checkRange slackOk 50 25 (by omega) = true := by
  decide

set_option maxRecDepth 500000 in
set_option maxHeartbeats 16000000 in
theorem slack_chk_75 :
    checkRange slackOk 75 25 (by omega) = true := by
  decide

set_option maxRecDepth 500000 in
set_option maxHeartbeats 16000000 in
theorem slack_chk_100 :
    checkRange slackOk 100 6 (by omega) = true := by
  decide

theorem k4minus_n6_ub_slack (g : Fin 106) :
    sumMatBlockTrace certBlocks g ≤ 2792508594871 * 768 - certObj g := by
  rw [sumMatBlockTrace_eq g]
  have hgLt := g.isLt
  by_cases h0 : g.val < 25
  · exact checkRange_sound slackOk 0 25 (by omega) slack_chk_0 g (by omega) h0
  by_cases h25 : g.val < 50
  · exact checkRange_sound slackOk 25 25 (by omega) slack_chk_25 g (by omega) h25
  by_cases h50 : g.val < 75
  · exact checkRange_sound slackOk 50 25 (by omega) slack_chk_50 g (by omega) h50
  by_cases h75 : g.val < 100
  · exact checkRange_sound slackOk 75 25 (by omega) slack_chk_75 g (by omega) h75
  exact checkRange_sound slackOk 100 6 (by omega) slack_chk_100 g (by omega) (by omega)

theorem k4minus_n6_ub_bound {α : Type u} [OrderedCommRing α]
    (p : Fin 106 → α)
    (hp : ∀ g : Fin 106, OrderedCommRing.le OrderedCommRing.zero (p g))
    (hgram : ∀ b ∈ certBlocks, IsGramPSD b p) :
    OrderedCommRing.le
      (sumRing (fun g => OrderedCommRing.mul (p g) (rIntCast (certObj g))))
      (OrderedCommRing.mul (rIntCast (2792508594871 * 768)) (sumRing p)) :=
  sdp_gram_upper_bound 2792508594871 768 certObj certBlocks certBlocks_D_nonneg k4minus_n6_ub_slack p hp hgram

end GodelAscension.FlagSDP_R2_K4Minus3Graph_N6
