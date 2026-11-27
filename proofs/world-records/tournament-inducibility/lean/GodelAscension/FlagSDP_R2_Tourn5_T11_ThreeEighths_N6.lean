/-
  AUTONOMOUSLY COMPILED BY GODEL-ASCENSION ROUND 2 (0-LLM, O(nnz) Sparse CoreKernel Compiler)
  Certificate kind: ldlt_gram (precomputed-Q + O(nnz) sparseSymDot + chunked decide) | G=34, B=450141001204061, denom=12, blocks=7
  Target rational bound: 450141001204061/1200000000000000
  Theory: t5_11_n6_rq
  Kernel guarantee: ZERO Mathlib, ZERO sorry, ZERO native_decide!
-/
import GodelAscension.CoreKernel

namespace GodelAscension.FlagSDP_R2_Tourn5_T11_ThreeEighths_N6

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

def certObj : Fin 34 → Int :=
  fun g => match g.val with | 14 => 7200000000000000 | 18 => 2400000000000000 | 19 => 2400000000000000 | 20 => 7200000000000000 | 21 => 4800000000000000 | 22 => 2400000000000000 | 25 => 2400000000000000 | 26 => 2400000000000000 | 28 => 14400000000000000 | 29 => 2400000000000000 | 30 => 4800000000000000 | 31 => 2400000000000000 | 32 => 4800000000000000 | _ => 0

def entries_0 : Fin 34 → List SE :=
  fun g => match g.val with
  | 0 => [SE.mk 0 0 12, SE.mk 0 1 2, SE.mk 0 4 4, SE.mk 0 5 12, SE.mk 1 1 8, SE.mk 1 4 12, SE.mk 1 5 8, SE.mk 4 4 28, SE.mk 4 5 16, SE.mk 5 5 24]
  | 1 => [SE.mk 0 1 6, SE.mk 0 5 12, SE.mk 0 7 6, SE.mk 1 4 6, SE.mk 1 5 12, SE.mk 4 4 12, SE.mk 4 5 6, SE.mk 4 6 18, SE.mk 4 7 6, SE.mk 5 5 12, SE.mk 5 7 6]
  | 2 => [SE.mk 0 0 12, SE.mk 0 4 6, SE.mk 0 5 6, SE.mk 1 5 6, SE.mk 1 6 12, SE.mk 1 7 6, SE.mk 4 4 12, SE.mk 4 5 18, SE.mk 4 6 6, SE.mk 4 7 6, SE.mk 5 5 12, SE.mk 5 7 6]
  | 3 => [SE.mk 0 1 4, SE.mk 0 4 4, SE.mk 0 5 6, SE.mk 0 7 6, SE.mk 1 4 4, SE.mk 1 5 2, SE.mk 1 6 4, SE.mk 1 7 6, SE.mk 2 4 2, SE.mk 3 4 2, SE.mk 4 4 12, SE.mk 4 5 4, SE.mk 4 6 4, SE.mk 4 8 4, SE.mk 4 9 4, SE.mk 5 5 8, SE.mk 5 6 8, SE.mk 5 7 12, SE.mk 6 6 8]
  | 4 => [SE.mk 0 4 6, SE.mk 0 7 6, SE.mk 1 6 6, SE.mk 1 9 6, SE.mk 2 6 6, SE.mk 3 6 6, SE.mk 4 6 6, SE.mk 4 7 6, SE.mk 4 9 6, SE.mk 5 5 12, SE.mk 5 8 12, SE.mk 6 7 12, SE.mk 7 7 12]
  | 5 => [SE.mk 0 8 6, SE.mk 0 9 6, SE.mk 1 5 6, SE.mk 1 6 6, SE.mk 2 6 6, SE.mk 2 7 6, SE.mk 3 3 12, SE.mk 4 5 6, SE.mk 4 6 6, SE.mk 4 8 6, SE.mk 4 9 6, SE.mk 5 8 6, SE.mk 5 9 6, SE.mk 7 8 6, SE.mk 7 9 6]
  | 6 => [SE.mk 0 4 2, SE.mk 0 5 4, SE.mk 0 6 4, SE.mk 0 7 8, SE.mk 1 1 4, SE.mk 1 2 2, SE.mk 1 4 4, SE.mk 1 5 2, SE.mk 1 8 4, SE.mk 1 9 2, SE.mk 2 4 2, SE.mk 2 5 2, SE.mk 3 6 6, SE.mk 4 4 4, SE.mk 4 5 6, SE.mk 4 6 4, SE.mk 4 7 8, SE.mk 4 8 4, SE.mk 4 9 2, SE.mk 5 5 4, SE.mk 5 6 4, SE.mk 5 7 2, SE.mk 5 8 4, SE.mk 5 9 8]
  | 7 => [SE.mk 0 4 10, SE.mk 1 8 10, SE.mk 2 6 10, SE.mk 3 5 10, SE.mk 4 8 10, SE.mk 5 7 10, SE.mk 6 9 20, SE.mk 7 7 20]
  | 8 => [SE.mk 0 2 2, SE.mk 0 8 4, SE.mk 0 9 12, SE.mk 1 1 4, SE.mk 1 2 2, SE.mk 1 4 8, SE.mk 1 5 4, SE.mk 2 4 4, SE.mk 2 5 4, SE.mk 3 3 12, SE.mk 4 4 4, SE.mk 4 5 4, SE.mk 4 8 12, SE.mk 4 9 4, SE.mk 5 5 8, SE.mk 5 8 8, SE.mk 5 9 8]
  | 9 => [SE.mk 0 0 12, SE.mk 0 4 8, SE.mk 1 1 4, SE.mk 1 2 2, SE.mk 1 3 2, SE.mk 1 6 4, SE.mk 1 8 4, SE.mk 1 9 4, SE.mk 4 4 4, SE.mk 4 5 12, SE.mk 4 6 4, SE.mk 4 7 12, SE.mk 5 5 8, SE.mk 5 6 8, SE.mk 5 7 12, SE.mk 6 6 8]
  | 10 => [SE.mk 0 4 2, SE.mk 0 5 6, SE.mk 0 6 2, SE.mk 0 7 6, SE.mk 1 3 2, SE.mk 1 5 4, SE.mk 1 6 2, SE.mk 1 7 4, SE.mk 1 8 2, SE.mk 1 9 2, SE.mk 2 5 4, SE.mk 3 4 2, SE.mk 4 5 8, SE.mk 4 6 6, SE.mk 4 7 10, SE.mk 4 8 2, SE.mk 4 9 2, SE.mk 5 6 4, SE.mk 5 7 2, SE.mk 5 9 4, SE.mk 6 6 8, SE.mk 6 7 4, SE.mk 6 8 4, SE.mk 7 7 4]
  | 11 => [SE.mk 0 4 6, SE.mk 0 5 2, SE.mk 0 7 4, SE.mk 1 3 2, SE.mk 1 6 2, SE.mk 1 7 2, SE.mk 1 8 2, SE.mk 1 9 4, SE.mk 2 5 2, SE.mk 2 6 4, SE.mk 3 4 2, SE.mk 3 5 2, SE.mk 4 5 2, SE.mk 4 6 2, SE.mk 4 7 6, SE.mk 4 8 2, SE.mk 4 9 4, SE.mk 5 5 4, SE.mk 5 6 4, SE.mk 5 7 4, SE.mk 5 8 4, SE.mk 6 6 8, SE.mk 6 7 8, SE.mk 6 8 4, SE.mk 6 9 4, SE.mk 7 7 12]
  | 12 => [SE.mk 0 8 8, SE.mk 1 1 4, SE.mk 1 6 4, SE.mk 2 2 4, SE.mk 2 3 2, SE.mk 2 8 4, SE.mk 2 9 4, SE.mk 3 3 12, SE.mk 4 4 4, SE.mk 4 6 4, SE.mk 4 9 8, SE.mk 5 6 8, SE.mk 5 8 4, SE.mk 5 9 4, SE.mk 6 6 8, SE.mk 7 8 12, SE.mk 7 9 12]
  | 13 => [SE.mk 0 2 2, SE.mk 0 6 2, SE.mk 0 8 2, SE.mk 1 5 2, SE.mk 1 6 2, SE.mk 1 9 2, SE.mk 2 3 2, SE.mk 2 7 2, SE.mk 2 8 2, SE.mk 2 9 4, SE.mk 3 4 2, SE.mk 3 6 4, SE.mk 3 7 2, SE.mk 3 8 2, SE.mk 4 6 2, SE.mk 4 7 2, SE.mk 4 9 6, SE.mk 5 6 2, SE.mk 5 7 2, SE.mk 5 8 4, SE.mk 5 9 2, SE.mk 6 6 8, SE.mk 6 7 12, SE.mk 6 8 2, SE.mk 6 9 2, SE.mk 7 7 4, SE.mk 7 8 6, SE.mk 7 9 6, SE.mk 8 8 4, SE.mk 8 9 2]
  | 14 => [SE.mk 0 8 6, SE.mk 1 9 6, SE.mk 2 4 6, SE.mk 2 6 12, SE.mk 3 7 6, SE.mk 3 8 6, SE.mk 3 9 6, SE.mk 4 6 6, SE.mk 5 8 6, SE.mk 5 9 6, SE.mk 7 8 6, SE.mk 7 9 6, SE.mk 8 9 12]
  | 15 => [SE.mk 0 1 2, SE.mk 0 2 4, SE.mk 0 6 2, SE.mk 0 9 6, SE.mk 1 4 4, SE.mk 1 5 4, SE.mk 1 7 2, SE.mk 1 9 2, SE.mk 2 4 2, SE.mk 2 5 2, SE.mk 3 4 2, SE.mk 3 6 4, SE.mk 3 8 2, SE.mk 4 6 6, SE.mk 4 7 4, SE.mk 4 8 6, SE.mk 4 9 4, SE.mk 5 5 4, SE.mk 5 6 4, SE.mk 5 7 10, SE.mk 5 8 2, SE.mk 5 9 2, SE.mk 6 7 4, SE.mk 6 8 4, SE.mk 7 8 2, SE.mk 7 9 2]
  | 16 => [SE.mk 0 1 2, SE.mk 0 2 2, SE.mk 0 6 4, SE.mk 0 8 2, SE.mk 1 5 2, SE.mk 1 6 2, SE.mk 1 7 2, SE.mk 1 8 2, SE.mk 2 6 2, SE.mk 2 7 4, SE.mk 2 8 2, SE.mk 3 4 2, SE.mk 3 5 2, SE.mk 3 6 4, SE.mk 3 8 2, SE.mk 4 5 4, SE.mk 4 6 4, SE.mk 4 8 6, SE.mk 4 9 4, SE.mk 5 6 2, SE.mk 5 7 4, SE.mk 5 9 6, SE.mk 6 6 4, SE.mk 6 7 4, SE.mk 6 8 2, SE.mk 6 9 2, SE.mk 7 7 8, SE.mk 7 8 2, SE.mk 7 9 6, SE.mk 8 9 2]
  | 17 => [SE.mk 0 2 2, SE.mk 0 3 2, SE.mk 0 6 4, SE.mk 1 1 4, SE.mk 1 8 4, SE.mk 2 2 4, SE.mk 2 8 4, SE.mk 2 9 4, SE.mk 3 6 8, SE.mk 3 8 4, SE.mk 4 4 4, SE.mk 4 6 4, SE.mk 4 9 8, SE.mk 5 6 8, SE.mk 5 8 4, SE.mk 5 9 4, SE.mk 7 7 8, SE.mk 7 8 12, SE.mk 7 9 4, SE.mk 9 9 8]
  | 18 => [SE.mk 0 3 2, SE.mk 0 9 6, SE.mk 1 3 2, SE.mk 1 5 2, SE.mk 1 8 2, SE.mk 1 9 2, SE.mk 2 5 4, SE.mk 2 6 2, SE.mk 2 7 6, SE.mk 2 9 2, SE.mk 3 4 2, SE.mk 3 6 2, SE.mk 3 7 2, SE.mk 3 8 4, SE.mk 4 5 2, SE.mk 4 6 2, SE.mk 4 7 4, SE.mk 4 9 6, SE.mk 5 6 6, SE.mk 5 8 2, SE.mk 6 7 4, SE.mk 6 8 6, SE.mk 6 9 2, SE.mk 7 8 8, SE.mk 8 8 4, SE.mk 8 9 2, SE.mk 9 9 8]
  | 19 => [SE.mk 0 3 2, SE.mk 1 9 2, SE.mk 2 3 4, SE.mk 2 6 4, SE.mk 2 8 4, SE.mk 2 9 8, SE.mk 3 7 8, SE.mk 3 9 6, SE.mk 4 6 2, SE.mk 4 8 2, SE.mk 5 6 2, SE.mk 5 8 2, SE.mk 6 7 4, SE.mk 6 8 6, SE.mk 6 9 6, SE.mk 7 8 12, SE.mk 8 8 4, SE.mk 8 9 10, SE.mk 9 9 8]
  | 20 => [SE.mk 0 3 2, SE.mk 0 8 4, SE.mk 0 9 6, SE.mk 1 2 4, SE.mk 1 4 2, SE.mk 1 8 4, SE.mk 1 9 2, SE.mk 2 4 10, SE.mk 2 5 4, SE.mk 3 4 2, SE.mk 3 5 2, SE.mk 3 8 6, SE.mk 3 9 6, SE.mk 4 4 4, SE.mk 4 5 2, SE.mk 4 8 2, SE.mk 4 9 2, SE.mk 5 8 8, SE.mk 5 9 8, SE.mk 8 8 8, SE.mk 8 9 4, SE.mk 9 9 8]
  | 21 => [SE.mk 0 3 6, SE.mk 1 2 2, SE.mk 1 8 4, SE.mk 2 2 4, SE.mk 2 3 2, SE.mk 2 8 12, SE.mk 2 9 4, SE.mk 3 5 4, SE.mk 3 9 12, SE.mk 4 4 4, SE.mk 4 8 8, SE.mk 5 8 8, SE.mk 8 8 8, SE.mk 8 9 8, SE.mk 9 9 24]
  | 22 => [SE.mk 0 4 6, SE.mk 0 5 2, SE.mk 0 6 2, SE.mk 0 7 4, SE.mk 1 2 4, SE.mk 1 3 2, SE.mk 1 4 2, SE.mk 1 6 2, SE.mk 1 8 2, SE.mk 1 9 2, SE.mk 2 4 4, SE.mk 3 4 2, SE.mk 3 5 4, SE.mk 4 4 4, SE.mk 4 5 2, SE.mk 4 7 4, SE.mk 4 8 2, SE.mk 4 9 2, SE.mk 5 6 4, SE.mk 5 7 8, SE.mk 5 8 4, SE.mk 5 9 4, SE.mk 6 8 8, SE.mk 6 9 8, SE.mk 7 7 8]
  | 23 => [SE.mk 0 1 18, SE.mk 4 6 36, SE.mk 5 5 36, SE.mk 7 7 36]
  | 24 => [SE.mk 0 1 6, SE.mk 0 2 2, SE.mk 0 6 4, SE.mk 1 3 2, SE.mk 1 7 4, SE.mk 2 7 4, SE.mk 3 4 4, SE.mk 4 5 4, SE.mk 4 6 8, SE.mk 4 8 4, SE.mk 4 9 4, SE.mk 5 5 8, SE.mk 5 6 4, SE.mk 5 7 4, SE.mk 5 9 4, SE.mk 6 6 12, SE.mk 6 7 4, SE.mk 6 8 4, SE.mk 7 7 16, SE.mk 7 9 4, SE.mk 8 8 4]
  | 25 => [SE.mk 0 2 2, SE.mk 0 6 2, SE.mk 0 8 2, SE.mk 0 9 6, SE.mk 1 4 2, SE.mk 1 6 2, SE.mk 1 7 6, SE.mk 1 8 2, SE.mk 2 4 4, SE.mk 2 5 6, SE.mk 3 4 2, SE.mk 3 5 2, SE.mk 3 6 2, SE.mk 3 7 2, SE.mk 3 8 4, SE.mk 4 5 2, SE.mk 4 6 2, SE.mk 4 7 4, SE.mk 4 8 6, SE.mk 4 9 2, SE.mk 5 5 4, SE.mk 5 6 2, SE.mk 5 7 2, SE.mk 5 8 2, SE.mk 5 9 4, SE.mk 6 8 2, SE.mk 6 9 6, SE.mk 7 9 4, SE.mk 8 8 4, SE.mk 8 9 2]
  | 26 => [SE.mk 0 8 4, SE.mk 1 6 2, SE.mk 1 9 2, SE.mk 2 3 2, SE.mk 2 5 2, SE.mk 2 6 2, SE.mk 2 7 2, SE.mk 2 8 4, SE.mk 2 9 4, SE.mk 3 5 2, SE.mk 3 6 2, SE.mk 3 7 6, SE.mk 3 8 4, SE.mk 4 6 2, SE.mk 4 7 2, SE.mk 4 8 2, SE.mk 4 9 2, SE.mk 5 6 2, SE.mk 5 9 2, SE.mk 6 6 4, SE.mk 6 7 8, SE.mk 6 8 2, SE.mk 6 9 6, SE.mk 7 8 6, SE.mk 7 9 6, SE.mk 8 9 10]
  | 27 => [SE.mk 2 3 6, SE.mk 2 9 12, SE.mk 3 7 12, SE.mk 6 6 12, SE.mk 6 7 12, SE.mk 6 9 12, SE.mk 7 8 12, SE.mk 8 8 12, SE.mk 8 9 12]
  | 28 => [SE.mk 0 3 6, SE.mk 1 3 6, SE.mk 2 2 24, SE.mk 3 5 12, SE.mk 4 4 12, SE.mk 8 8 24, SE.mk 8 9 24, SE.mk 9 9 24]
  | 29 => [SE.mk 0 3 2, SE.mk 0 6 2, SE.mk 0 8 2, SE.mk 1 7 2, SE.mk 1 8 4, SE.mk 2 3 2, SE.mk 2 5 2, SE.mk 2 6 4, SE.mk 2 7 4, SE.mk 2 8 4, SE.mk 2 9 2, SE.mk 3 4 2, SE.mk 3 5 4, SE.mk 3 7 2, SE.mk 3 9 6, SE.mk 4 5 2, SE.mk 4 7 2, SE.mk 4 8 6, SE.mk 5 8 2, SE.mk 5 9 2, SE.mk 6 8 4, SE.mk 6 9 8, SE.mk 7 8 2, SE.mk 7 9 6, SE.mk 8 8 8, SE.mk 8 9 4, SE.mk 9 9 8]
  | 30 => [SE.mk 0 3 2, SE.mk 0 6 2, SE.mk 0 8 2, SE.mk 1 2 2, SE.mk 1 3 2, SE.mk 1 6 2, SE.mk 2 2 4, SE.mk 2 7 4, SE.mk 2 8 6, SE.mk 2 9 2, SE.mk 3 5 4, SE.mk 3 6 2, SE.mk 3 7 4, SE.mk 3 8 4, SE.mk 4 4 4, SE.mk 4 6 2, SE.mk 4 7 2, SE.mk 4 8 2, SE.mk 4 9 2, SE.mk 5 6 2, SE.mk 5 8 4, SE.mk 5 9 2, SE.mk 6 8 2, SE.mk 6 9 6, SE.mk 7 8 2, SE.mk 7 9 6, SE.mk 8 8 4, SE.mk 8 9 10, SE.mk 9 9 8]
  | 31 => [SE.mk 0 2 2, SE.mk 0 6 2, SE.mk 0 8 4, SE.mk 1 4 2, SE.mk 1 7 2, SE.mk 1 9 4, SE.mk 2 3 2, SE.mk 2 4 4, SE.mk 2 5 2, SE.mk 2 6 4, SE.mk 3 4 4, SE.mk 3 5 2, SE.mk 3 9 6, SE.mk 4 7 2, SE.mk 4 8 2, SE.mk 4 9 2, SE.mk 5 6 2, SE.mk 5 7 4, SE.mk 5 8 2, SE.mk 5 9 4, SE.mk 6 7 4, SE.mk 6 8 10, SE.mk 6 9 2, SE.mk 7 8 4, SE.mk 7 9 8, SE.mk 8 8 4, SE.mk 8 9 2]
  | 32 => [SE.mk 0 1 2, SE.mk 0 3 2, SE.mk 0 6 4, SE.mk 1 2 2, SE.mk 1 3 4, SE.mk 2 2 4, SE.mk 2 7 8, SE.mk 3 4 4, SE.mk 3 5 4, SE.mk 4 4 4, SE.mk 4 5 4, SE.mk 4 9 4, SE.mk 5 6 4, SE.mk 5 9 4, SE.mk 6 8 12, SE.mk 6 9 4, SE.mk 7 7 8, SE.mk 7 8 4, SE.mk 7 9 4, SE.mk 8 8 8, SE.mk 8 9 4, SE.mk 9 9 8]
  | _ => [SE.mk 0 2 2, SE.mk 0 6 4, SE.mk 1 3 2, SE.mk 1 7 4, SE.mk 2 3 2, SE.mk 2 7 4, SE.mk 2 9 4, SE.mk 3 4 4, SE.mk 3 7 4, SE.mk 4 7 4, SE.mk 4 9 4, SE.mk 5 5 4, SE.mk 5 8 8, SE.mk 6 6 16, SE.mk 6 7 8, SE.mk 6 9 8, SE.mk 7 7 4, SE.mk 7 9 8, SE.mk 8 8 16]

def block_0 : LdltMatBlock 34 where
  dim  := 10
  rank := 8
  D    := fun k => match k.val with | 0 => 6139696 | 1 => 4234820 | 2 => 150656 | 3 => 710200000000 | 4 => 4 | 5 => 4 | 6 => 16 | _ => 16
  L    := fun i => match i.val with
    | 0 => (fun k => match k.val with | 0 => (-6456) | 1 => (-675) | 2 => (-1617) | 3 => 4 | _ => 0)
    | 1 => (fun k => match k.val with | 0 => 10000 | _ => 0)
    | 2 => (fun k => match k.val with | 0 => 3048 | 1 => 1916 | 2 => 10000 | _ => 0)
    | 3 => (fun k => match k.val with | 0 => (-3228) | 1 => 10000 | _ => 0)
    | 4 => (fun k => match k.val with | 0 => (-6524) | 1 => (-958) | 2 => (-5000) | 4 => (-8) | 5 => (-5) | 6 => 35 | 7 => (-1460) | _ => 0)
    | 5 => (fun k => match k.val with | 0 => 1738 | 1 => (-479) | 2 => (-2501) | 4 => 8809 | 5 => (-980) | 6 => 5000 | _ => 0)
    | 6 => (fun k => match k.val with | 0 => 1738 | 1 => (-479) | 2 => (-2499) | 4 => (-8830) | 5 => 963 | 6 => (-4937) | 7 => 5000 | _ => 0)
    | 7 => (fun k => match k.val with | 0 => (-1738) | 1 => 479 | 2 => 2500 | 4 => 10000 | _ => 0)
    | 8 => (fun k => match k.val with | 0 => (-2545) | 1 => (-2190) | 2 => 2096 | 3 => 1 | 4 => (-3456) | 5 => (-9272) | 6 => (-3722) | _ => (-543))
    | _ => (fun k => match k.val with | 0 => 5649 | 1 => (-1994) | 2 => 1213 | 3 => (-3) | 4 => (-5662) | 5 => 10000 | _ => 0)
  A    := fun g i j => sparseSymAt (entries_0 g) i.val j.val

set_option maxRecDepth 500000 in
set_option maxHeartbeats 8000000 in
theorem block_0_D_nonneg : ∀ k : Fin 8, 0 ≤ block_0.D k := by
  have h : allFin 8 (fun k => decide (0 ≤ block_0.D k)) = true := by decide
  intro k
  exact of_decide_eq_true ((allFin_true_iff.mp h) k)

def Qlo_0 : Fin 10 → Fin 10 → Int :=
  fun i => match i.val with
    | 0 => (fun j => match j.val with | 0 => 269588744787940 | _ => 0)
    | 1 => (fun j => match j.val with | 0 => (-396378773760000) | 1 => 613969600000000 | _ => 0)
    | 2 => (fun j => match j.val with | 0 => (-128729250468048) | 1 => 187137934080000 | 2 => 87651503677504 | _ => 0)
    | 3 => (fun j => match j.val with | 0 => 99366033169728 | 1 => (-198189386880000) | 2 => 20731026078976 | 3 => 487457534084864 | _ => 0)
    | 4 => (fun j => match j.val with | 0 => 262554012114024 | 1 => (-400553767040000) | 2 => (-137394718878752) | 3 => 88729180400512 | 4 => 268974277084932 | _ => 0)
    | 5 => (fun j => match j.val with | 0 => (-66912137212236) | 1 => 106707916480000 | 2 => 24870101040624 | 3 => (-54730103239744) | 4 => (-65789006222600) | 5 => 20460544886024 | _ => 0)
    | 6 => (fun j => match j.val with | 0 => (-66912624433740) | 1 => 106707916480000 | 2 => 24873114160624 | 3 => (-54730103239744) | 4 => (-65790634621732) | 5 => 20458367200348 | 6 => 20459429659080 | _ => 0)
    | 7 => (fun j => match j.val with | 0 => 66912380822988 | 1 => (-106707916480000) | 2 => (-24871607600624) | 3 => 54730103239744 | 4 => 65789761720312 | 5 => (-20459101499844) | 6 => (-20459053779844) | 7 => 20459477219844 | _ => 0)
    | 8 => (fun j => match j.val with | 0 => 109468712450728 | 1 => (-156255263200000) | 2 => (-62238328576160) | 3 => (-42303359039040) | 4 => 109246806784272 | 5 => (-23504932620312) | 6 => (-23503580962584) | 7 => 23504095415960 | 8 => 61450267061904 | _ => 0)
    | _ => (fun j => match j.val with | 0 => (-227032413160200) | 1 => 346831427040000 | 2 => 91362529492512 | 3 => (-196399495448512) | 4 => (-219096978285072) | 5 => 63866802934912 | 6 => 63867645634440 | 7 => (-63867450866872) | 8 => (-71523589679104) | _ => 219376868709456)

def Qmat_0 (i j : Fin 10) : Int :=
  if j.val ≤ i.val then Qlo_0 i j else Qlo_0 j i

theorem block_0_Q_symm (i j : Fin 10) : Qmat_0 i j = Qmat_0 j i := by
  unfold Qmat_0
  by_cases h1 : j.val ≤ i.val
  · by_cases h2 : i.val ≤ j.val
    · have hij : i = j := Fin.ext (by omega)
      subst hij; simp
    · simp [h1, h2]
  · have h2 : i.val ≤ j.val := by omega
    simp [h1, h2]

def block_0_QrowOk (r : Fin 10) : Prop :=
  allFin (r.val + 1) (fun j => decide (matBlockQ block_0 r ⟨j.val, Nat.lt_of_lt_of_le j.isLt (Nat.succ_le_of_lt r.isLt)⟩ = Qlo_0 r ⟨j.val, Nat.lt_of_lt_of_le j.isLt (Nat.succ_le_of_lt r.isLt)⟩)) = true

instance block_0_QrowOk_dec (r : Fin 10) : Decidable (block_0_QrowOk r) :=
  inferInstanceAs (Decidable (_ = true))

set_option maxRecDepth 500000 in
set_option maxHeartbeats 16000000 in
theorem block_0_Qchk_0 :
    checkRange block_0_QrowOk 0 10 (by omega) = true := by
  decide

theorem block_0_Qrow_all (r : Fin 10) : block_0_QrowOk r := by
  have hrLt := r.isLt
  exact checkRange_sound block_0_QrowOk 0 10 (by omega) block_0_Qchk_0 r (by omega) (by omega)

theorem block_0_Q_eq_lo (i j : Fin 10) (hji : j.val ≤ i.val) : matBlockQ block_0 i j = Qlo_0 i j := by
  have hr := block_0_Qrow_all i
  have hj := of_decide_eq_true ((allFin_true_iff.mp hr) ⟨j.val, by omega⟩)
  have hfin : (⟨j.val, Nat.lt_of_lt_of_le (by omega : j.val < i.val + 1) (Nat.succ_le_of_lt i.isLt)⟩ : Fin 10) = j := Fin.ext rfl
  rwa [hfin] at hj

theorem block_0_Q_eq (i j : Fin 10) : matBlockQ block_0 i j = Qmat_0 i j := by
  unfold Qmat_0
  by_cases hji : j.val ≤ i.val
  · simp only [hji, ↓reduceIte]
    exact block_0_Q_eq_lo i j hji
  · simp only [hji, ↓reduceIte]
    rw [matBlockQ_symm block_0 i j]
    exact block_0_Q_eq_lo j i (by omega)

def fastTrace_0 (g : Fin 34) : Int :=
  sparseSymDot 10 Qmat_0 (entries_0 g)

theorem block_0_trace_eq (g : Fin 34) : matBlockTrace block_0 g = fastTrace_0 g := by
  unfold matBlockTrace fastTrace_0
  have hq : sumInt (fun i : Fin 10 => sumInt (fun j : Fin 10 => matBlockQ block_0 i j * sparseSymAt (entries_0 g) i.val j.val)) =
            sumInt (fun i : Fin 10 => sumInt (fun j : Fin 10 => Qmat_0 i j * sparseSymAt (entries_0 g) i.val j.val)) := by
    apply sumInt_congr; intro i
    apply sumInt_congr; intro j
    rw [block_0_Q_eq i j]
  change sumInt (fun i : Fin 10 => sumInt (fun j : Fin 10 => matBlockQ block_0 i j * sparseSymAt (entries_0 g) i.val j.val)) = _
  rw [hq]
  exact sumInt_sparseSymAt Qmat_0 block_0_Q_symm (entries_0 g)

def entries_1 : Fin 34 → List SE :=
  fun g => match g.val with
  | 0 => [SE.mk 0 0 20, SE.mk 0 1 8, SE.mk 1 1 8]
  | 1 => [SE.mk 0 0 12, SE.mk 0 1 6, SE.mk 0 2 18, SE.mk 0 3 6, SE.mk 1 1 (-12), SE.mk 1 3 6]
  | 2 => [SE.mk 0 0 12, SE.mk 0 1 6, SE.mk 0 2 (-6), SE.mk 0 3 (-6), SE.mk 1 1 12, SE.mk 1 3 (-6)]
  | 3 => [SE.mk 0 0 12, SE.mk 0 1 (-4), SE.mk 0 2 4, SE.mk 1 2 8, SE.mk 2 2 8]
  | 4 => [SE.mk 0 2 (-6), SE.mk 0 3 (-6), SE.mk 0 5 (-6), SE.mk 1 1 12, SE.mk 3 3 12]
  | 5 => [SE.mk 0 1 (-6), SE.mk 0 2 (-6), SE.mk 0 4 6, SE.mk 0 5 (-6), SE.mk 1 4 6, SE.mk 1 5 (-6), SE.mk 3 4 (-6), SE.mk 3 5 6]
  | 6 => [SE.mk 0 0 (-4), SE.mk 0 1 2, SE.mk 0 3 (-8), SE.mk 0 4 4, SE.mk 0 5 (-2), SE.mk 1 1 4, SE.mk 1 3 (-2)]
  | 7 => [SE.mk 0 4 (-10), SE.mk 1 3 (-10), SE.mk 3 3 20]
  | 8 => [SE.mk 0 0 (-4), SE.mk 0 1 (-4), SE.mk 0 4 12, SE.mk 0 5 (-4), SE.mk 1 1 (-8), SE.mk 1 4 8, SE.mk 1 5 (-8)]
  | 9 => [SE.mk 0 0 (-4), SE.mk 0 1 12, SE.mk 0 2 (-4), SE.mk 0 3 (-12), SE.mk 1 1 8, SE.mk 1 2 (-8), SE.mk 1 3 (-12), SE.mk 2 2 (-8)]
  | 10 => [SE.mk 0 1 4, SE.mk 0 2 2, SE.mk 0 3 (-2), SE.mk 0 4 2, SE.mk 0 5 2, SE.mk 1 3 (-2), SE.mk 3 3 4]
  | 11 => [SE.mk 0 1 2, SE.mk 0 2 (-2), SE.mk 0 3 (-2), SE.mk 0 4 (-2), SE.mk 1 1 4, SE.mk 1 3 (-4), SE.mk 3 3 12]
  | 12 => [SE.mk 0 0 (-4), SE.mk 0 2 (-4), SE.mk 0 5 (-8), SE.mk 1 2 (-8), SE.mk 1 4 4, SE.mk 1 5 (-4), SE.mk 2 2 (-8), SE.mk 3 4 (-12), SE.mk 3 5 12]
  | 13 => [SE.mk 0 2 (-2), SE.mk 0 3 2, SE.mk 0 5 (-2), SE.mk 1 2 (-2), SE.mk 1 3 2, SE.mk 1 5 (-2), SE.mk 2 4 (-2), SE.mk 2 5 (-2), SE.mk 3 3 (-4), SE.mk 3 4 (-2), SE.mk 3 5 (-2), SE.mk 4 4 4, SE.mk 4 5 2]
  | 14 => [SE.mk 0 2 (-6), SE.mk 1 4 (-6), SE.mk 1 5 (-6), SE.mk 3 4 6, SE.mk 3 5 (-6), SE.mk 4 5 (-12)]
  | 15 => [SE.mk 0 2 6, SE.mk 0 3 4, SE.mk 0 4 6, SE.mk 1 1 (-4), SE.mk 1 3 10, SE.mk 1 4 2, SE.mk 1 5 2, SE.mk 2 3 (-4), SE.mk 2 4 4, SE.mk 3 4 2, SE.mk 3 5 (-2)]
  | 16 => [SE.mk 0 1 (-4), SE.mk 0 4 2, SE.mk 1 2 2, SE.mk 1 3 4, SE.mk 1 5 2, SE.mk 2 2 4, SE.mk 2 3 (-4), SE.mk 2 4 2, SE.mk 2 5 (-2), SE.mk 3 3 (-8), SE.mk 3 4 (-2), SE.mk 3 5 2, SE.mk 4 5 2]
  | 17 => [SE.mk 0 0 (-4), SE.mk 0 2 (-4), SE.mk 1 4 (-4), SE.mk 1 5 (-4), SE.mk 3 3 (-8), SE.mk 3 4 (-12), SE.mk 3 5 4, SE.mk 5 5 (-8)]
  | 18 => [SE.mk 0 1 (-2), SE.mk 0 2 (-2), SE.mk 0 3 4, SE.mk 0 5 2, SE.mk 1 2 2, SE.mk 1 4 2, SE.mk 2 3 4, SE.mk 2 4 (-2), SE.mk 2 5 2, SE.mk 3 4 (-4), SE.mk 4 4 4, SE.mk 4 5 2]
  | 19 => [SE.mk 0 2 (-2), SE.mk 0 4 (-2), SE.mk 1 2 (-2), SE.mk 1 4 (-2), SE.mk 2 3 4, SE.mk 2 4 (-6), SE.mk 2 5 (-2), SE.mk 3 4 12, SE.mk 4 4 (-4), SE.mk 4 5 (-2), SE.mk 5 5 8]
  | 20 => [SE.mk 0 0 (-4), SE.mk 0 1 (-2), SE.mk 0 4 (-2), SE.mk 0 5 2, SE.mk 1 5 4, SE.mk 4 4 8, SE.mk 4 5 (-4), SE.mk 5 5 8]
  | 21 => [SE.mk 0 0 (-4), SE.mk 0 4 (-8), SE.mk 1 4 (-8), SE.mk 4 4 (-8), SE.mk 5 5 (-8)]
  | 22 => [SE.mk 0 0 (-4), SE.mk 0 1 2, SE.mk 0 3 (-4), SE.mk 0 4 (-2), SE.mk 0 5 2, SE.mk 1 3 (-8), SE.mk 3 3 8]
  | 23 => [SE.mk 0 2 36, SE.mk 1 1 (-36), SE.mk 3 3 (-36)]
  | 24 => [SE.mk 0 1 (-4), SE.mk 0 2 8, SE.mk 0 4 4, SE.mk 0 5 4, SE.mk 1 1 (-8), SE.mk 1 2 4, SE.mk 1 3 4, SE.mk 1 5 4, SE.mk 2 2 4, SE.mk 2 3 (-4), SE.mk 2 4 4, SE.mk 3 3 (-16), SE.mk 3 5 4, SE.mk 4 4 (-4)]
  | 25 => [SE.mk 0 1 (-2), SE.mk 0 2 2, SE.mk 0 3 4, SE.mk 0 4 2, SE.mk 0 5 2, SE.mk 1 1 (-4), SE.mk 1 2 2, SE.mk 1 3 2, SE.mk 1 4 2, SE.mk 2 4 2, SE.mk 2 5 2, SE.mk 3 5 (-4), SE.mk 4 4 4, SE.mk 4 5 (-2)]
  | 26 => [SE.mk 0 2 (-2), SE.mk 0 3 2, SE.mk 0 4 (-2), SE.mk 0 5 (-2), SE.mk 1 2 (-2), SE.mk 1 5 (-2), SE.mk 2 2 (-4), SE.mk 2 3 4, SE.mk 2 4 (-2), SE.mk 2 5 2, SE.mk 3 4 2, SE.mk 3 5 (-2), SE.mk 4 5 (-2)]
  | 27 => [SE.mk 2 2 (-12), SE.mk 2 3 12, SE.mk 2 5 12, SE.mk 3 4 12, SE.mk 4 4 (-12), SE.mk 4 5 (-12)]
  | 28 => [SE.mk 0 0 (-12), SE.mk 4 4 (-24), SE.mk 4 5 24, SE.mk 5 5 (-24)]
  | 29 => [SE.mk 0 1 (-2), SE.mk 0 3 2, SE.mk 0 4 (-6), SE.mk 1 4 (-2), SE.mk 1 5 2, SE.mk 3 4 2, SE.mk 3 5 (-2)]
  | 30 => [SE.mk 0 0 (-4), SE.mk 0 2 (-2), SE.mk 0 3 2, SE.mk 0 4 (-2), SE.mk 0 5 2, SE.mk 1 2 (-2), SE.mk 1 5 2, SE.mk 2 4 (-2), SE.mk 2 5 (-2), SE.mk 3 4 (-2), SE.mk 3 5 6, SE.mk 4 4 (-4), SE.mk 4 5 6]
  | 31 => [SE.mk 0 3 2, SE.mk 0 4 (-2), SE.mk 0 5 (-2), SE.mk 1 2 (-2), SE.mk 1 3 4, SE.mk 1 4 (-2), SE.mk 2 3 (-4), SE.mk 2 4 2, SE.mk 2 5 (-2), SE.mk 3 4 4, SE.mk 3 5 (-8), SE.mk 4 4 4, SE.mk 4 5 (-2)]
  | 32 => [SE.mk 0 0 (-4), SE.mk 0 1 (-4), SE.mk 0 5 4, SE.mk 1 2 4, SE.mk 1 5 4, SE.mk 2 4 4, SE.mk 2 5 4, SE.mk 3 3 (-8), SE.mk 3 4 (-4), SE.mk 3 5 4, SE.mk 4 4 (-8), SE.mk 4 5 4, SE.mk 5 5 (-8)]
  | _ => [SE.mk 0 3 4, SE.mk 0 5 4, SE.mk 1 1 (-4), SE.mk 3 3 (-4)]

def block_1 : LdltMatBlock 34 where
  dim  := 6
  rank := 6
  D    := fun k => match k.val with | 0 => 7149548 | 1 => 5064656 | 2 => 414276 | 3 => 28726000000000 | 4 => 16 | _ => 400000000
  L    := fun i => match i.val with
    | 0 => (fun k => match k.val with | 2 => (-1) | 4 => (-3107) | 5 => 1 | _ => 0)
    | 1 => (fun k => match k.val with | 0 => (-560) | 1 => (-1079) | 2 => (-3411) | 3 => 1 | _ => 0)
    | 2 => (fun k => match k.val with | 0 => 10000 | _ => 0)
    | 3 => (fun k => match k.val with | 0 => 500 | 1 => 1148 | 2 => 10000 | _ => 0)
    | 4 => (fun k => match k.val with | 0 => (-959) | 1 => 5000 | _ => 0)
    | _ => (fun k => match k.val with | 0 => 1519 | 1 => (-3921) | 2 => 3412 | 3 => (-1) | 4 => 5000 | _ => 0)
  A    := fun g i j => sparseSymAt (entries_1 g) i.val j.val

set_option maxRecDepth 500000 in
set_option maxHeartbeats 8000000 in
theorem block_1_D_nonneg : ∀ k : Fin 6, 0 ≤ block_1.D k := by
  have h : allFin 6 (fun k => decide (0 ≤ block_1.D k)) = true := by decide
  intro k
  exact of_decide_eq_true ((allFin_true_iff.mp h) k)

def Qlo_1 : Fin 6 → Fin 6 → Int :=
  fun i => match i.val with
    | 0 => (fun j => match j.val with | 0 => 554869460 | _ => 0)
    | 1 => (fun j => match j.val with | 0 => 1413095436 | 1 => 41684646951092 | _ => 0)
    | 2 => (fun j => match j.val with | 1 => (-40037468800000) | 2 => 714954800000000 | _ => 0)
    | 3 => (fun j => match j.val with | 0 => (-4142760000) | 1 => (-22406376669952) | 2 => 35747740000000 | 3 => 49889717401024 | _ => 0)
    | 4 => (fun j => match j.val with | 1 => (-23484225862080) | 2 => (-68564165320000) | 3 => 25642917174000 | 4 => 133191703454188 | _ => 0)
    | _ => (fun j => match j.val with | 0 => (-1662069712) | 1 => (-18201834184448) | 2 => 108601634120000 | 3 => (-3232397744048) | 4 => (-109707477592108) | _ => 127911125286268)

def Qmat_1 (i j : Fin 6) : Int :=
  if j.val ≤ i.val then Qlo_1 i j else Qlo_1 j i

theorem block_1_Q_symm (i j : Fin 6) : Qmat_1 i j = Qmat_1 j i := by
  unfold Qmat_1
  by_cases h1 : j.val ≤ i.val
  · by_cases h2 : i.val ≤ j.val
    · have hij : i = j := Fin.ext (by omega)
      subst hij; simp
    · simp [h1, h2]
  · have h2 : i.val ≤ j.val := by omega
    simp [h1, h2]

def block_1_QrowOk (r : Fin 6) : Prop :=
  allFin (r.val + 1) (fun j => decide (matBlockQ block_1 r ⟨j.val, Nat.lt_of_lt_of_le j.isLt (Nat.succ_le_of_lt r.isLt)⟩ = Qlo_1 r ⟨j.val, Nat.lt_of_lt_of_le j.isLt (Nat.succ_le_of_lt r.isLt)⟩)) = true

instance block_1_QrowOk_dec (r : Fin 6) : Decidable (block_1_QrowOk r) :=
  inferInstanceAs (Decidable (_ = true))

set_option maxRecDepth 500000 in
set_option maxHeartbeats 16000000 in
theorem block_1_Qchk_0 :
    checkRange block_1_QrowOk 0 6 (by omega) = true := by
  decide

theorem block_1_Qrow_all (r : Fin 6) : block_1_QrowOk r := by
  have hrLt := r.isLt
  exact checkRange_sound block_1_QrowOk 0 6 (by omega) block_1_Qchk_0 r (by omega) (by omega)

theorem block_1_Q_eq_lo (i j : Fin 6) (hji : j.val ≤ i.val) : matBlockQ block_1 i j = Qlo_1 i j := by
  have hr := block_1_Qrow_all i
  have hj := of_decide_eq_true ((allFin_true_iff.mp hr) ⟨j.val, by omega⟩)
  have hfin : (⟨j.val, Nat.lt_of_lt_of_le (by omega : j.val < i.val + 1) (Nat.succ_le_of_lt i.isLt)⟩ : Fin 6) = j := Fin.ext rfl
  rwa [hfin] at hj

theorem block_1_Q_eq (i j : Fin 6) : matBlockQ block_1 i j = Qmat_1 i j := by
  unfold Qmat_1
  by_cases hji : j.val ≤ i.val
  · simp only [hji, ↓reduceIte]
    exact block_1_Q_eq_lo i j hji
  · simp only [hji, ↓reduceIte]
    rw [matBlockQ_symm block_1 i j]
    exact block_1_Q_eq_lo j i (by omega)

def fastTrace_1 (g : Fin 34) : Int :=
  sparseSymDot 6 Qmat_1 (entries_1 g)

theorem block_1_trace_eq (g : Fin 34) : matBlockTrace block_1 g = fastTrace_1 g := by
  unfold matBlockTrace fastTrace_1
  have hq : sumInt (fun i : Fin 6 => sumInt (fun j : Fin 6 => matBlockQ block_1 i j * sparseSymAt (entries_1 g) i.val j.val)) =
            sumInt (fun i : Fin 6 => sumInt (fun j : Fin 6 => Qmat_1 i j * sparseSymAt (entries_1 g) i.val j.val)) := by
    apply sumInt_congr; intro i
    apply sumInt_congr; intro j
    rw [block_1_Q_eq i j]
  change sumInt (fun i : Fin 6 => sumInt (fun j : Fin 6 => matBlockQ block_1 i j * sparseSymAt (entries_1 g) i.val j.val)) = _
  rw [hq]
  exact sumInt_sparseSymAt Qmat_1 block_1_Q_symm (entries_1 g)

def entries_2 : Fin 34 → List SE :=
  fun g => match g.val with
  | 0 => [SE.mk 0 0 4, SE.mk 0 4 4, SE.mk 0 5 4, SE.mk 4 4 12, SE.mk 4 5 8, SE.mk 5 5 12]
  | 1 => [SE.mk 0 6 6, SE.mk 4 5 6, SE.mk 4 6 6, SE.mk 5 6 6]
  | 2 => [SE.mk 0 5 6, SE.mk 1 4 6, SE.mk 1 5 6, SE.mk 4 6 6]
  | 3 => [SE.mk 0 4 2, SE.mk 0 6 2, SE.mk 4 6 2, SE.mk 4 7 2, SE.mk 4 8 2, SE.mk 5 6 4, SE.mk 5 7 2, SE.mk 5 8 2, SE.mk 6 6 4]
  | 4 => [SE.mk 1 7 6, SE.mk 6 8 6]
  | 5 => [SE.mk 1 9 6, SE.mk 6 9 6]
  | 6 => [SE.mk 0 7 2, SE.mk 0 8 2, SE.mk 4 5 2, SE.mk 4 8 2, SE.mk 4 9 4, SE.mk 5 7 4, SE.mk 5 8 2]
  | 7 => [SE.mk 7 8 10]
  | 8 => [SE.mk 0 9 4, SE.mk 4 4 4, SE.mk 4 9 4, SE.mk 5 9 8]
  | 9 => [SE.mk 0 1 4, SE.mk 1 1 4, SE.mk 1 5 4, SE.mk 4 7 4, SE.mk 4 8 4, SE.mk 5 5 4]
  | 10 => [SE.mk 0 7 2, SE.mk 1 4 2, SE.mk 1 6 2, SE.mk 1 8 2, SE.mk 2 4 2, SE.mk 5 6 2, SE.mk 5 8 2, SE.mk 6 7 2]
  | 11 => [SE.mk 1 6 2, SE.mk 1 7 2, SE.mk 1 8 2, SE.mk 6 7 2, SE.mk 6 8 2, SE.mk 7 8 2]
  | 12 => [SE.mk 7 9 4, SE.mk 8 9 4]
  | 13 => [SE.mk 2 7 2, SE.mk 2 8 2, SE.mk 7 8 2]
  | 14 => [SE.mk 3 6 6]
  | 15 => [SE.mk 0 2 2, SE.mk 2 5 2, SE.mk 4 6 2, SE.mk 4 7 2, SE.mk 5 9 2, SE.mk 6 8 2, SE.mk 6 9 2]
  | 16 => [SE.mk 2 6 2, SE.mk 6 7 2, SE.mk 6 9 2, SE.mk 7 8 2, SE.mk 8 9 2]
  | 17 => [SE.mk 7 7 4, SE.mk 8 9 4, SE.mk 9 9 4]
  | 18 => [SE.mk 1 2 2, SE.mk 1 3 2, SE.mk 1 9 2, SE.mk 2 9 2]
  | 19 => [SE.mk 2 3 2]
  | 20 => [SE.mk 0 3 2, SE.mk 3 4 2, SE.mk 3 5 2, SE.mk 4 9 2, SE.mk 5 9 2, SE.mk 9 9 4]
  | 21 => [SE.mk 3 9 4, SE.mk 9 9 4]
  | 22 => [SE.mk 0 8 2, SE.mk 3 4 2, SE.mk 4 7 2, SE.mk 5 7 2, SE.mk 5 8 2, SE.mk 7 7 4, SE.mk 8 8 4]
  | 23 => [SE.mk 6 6 36]
  | 24 => [SE.mk 2 6 4, SE.mk 6 6 4, SE.mk 6 7 4, SE.mk 8 8 4]
  | 25 => [SE.mk 0 9 2, SE.mk 2 4 2, SE.mk 2 5 2, SE.mk 3 5 2, SE.mk 4 8 2, SE.mk 7 9 2]
  | 26 => [SE.mk 2 8 2, SE.mk 3 7 2]
  | 28 => [SE.mk 3 3 12]
  | 29 => [SE.mk 2 9 2, SE.mk 3 7 2, SE.mk 8 9 2]
  | 30 => [SE.mk 3 8 2, SE.mk 3 9 2, SE.mk 7 9 2]
  | 31 => [SE.mk 3 6 2, SE.mk 6 8 2, SE.mk 6 9 2, SE.mk 7 9 2]
  | 32 => [SE.mk 2 2 4, SE.mk 3 8 4, SE.mk 7 7 4]
  | 33 => [SE.mk 2 7 4, SE.mk 8 8 4]
  | _ => []

def block_2 : LdltMatBlock 34 where
  dim  := 10
  rank := 10
  D    := fun k => match k.val with | 0 => 1002971200000000 | 1 => 5 | 2 => 5 | 3 => 1 | 4 => 1 | 5 => 1 | 6 => 1 | 7 => 4 | 8 => 4 | _ => 100000000
  L    := fun i => match i.val with
    | 0 => (fun k => match k.val with | 1 => 29 | 2 => (-9997) | 3 => 87 | 4 => (-1489) | 5 => 1366 | 6 => 10000 | _ => 0)
    | 1 => (fun k => match k.val with | 1 => 10000 | _ => 0)
    | 2 => (fun k => match k.val with | 0 => 1 | _ => 0)
    | 3 => (fun k => match k.val with | 1 => (-36) | 2 => 10000 | _ => 0)
    | 4 => (fun k => match k.val with | 1 => 1 | 2 => (-1) | 3 => 11 | 4 => 437 | 5 => (-354) | 6 => (-2618) | 7 => (-1878) | 8 => (-3103) | 9 => 1 | _ => 0)
    | 5 => (fun k => match k.val with | 1 => 4777 | 2 => (-4976) | 3 => 5326 | 4 => (-8925) | 5 => (-843) | 6 => (-5131) | 7 => 5000 | _ => 0)
    | 6 => (fun k => match k.val with | 1 => (-4736) | 2 => (-5026) | 3 => (-5431) | 4 => 10000 | _ => 0)
    | 7 => (fun k => match k.val with | 1 => (-266) | 2 => 19 | 3 => 7248 | 4 => 2749 | 5 => 10000 | _ => 0)
    | 8 => (fun k => match k.val with | 1 => 4594 | 2 => 5027 | 3 => 10000 | _ => 0)
    | _ => (fun k => match k.val with | 1 => (-4729) | 2 => 4975 | 3 => (-6826) | 4 => 6390 | 5 => (-845) | 6 => 4384 | 7 => (-2775) | 8 => 5000 | _ => 0)
  A    := fun g i j => sparseSymAt (entries_2 g) i.val j.val

set_option maxRecDepth 500000 in
set_option maxHeartbeats 8000000 in
theorem block_2_D_nonneg : ∀ k : Fin 10, 0 ≤ block_2.D k := by
  have h : allFin 10 (fun k => decide (0 ≤ block_2.D k)) = true := by decide
  intro k
  exact of_decide_eq_true ((allFin_true_iff.mp h) k)

def Qlo_2 : Fin 10 → Fin 10 → Int :=
  fun i => match i.val with
    | 0 => (fun j => match j.val with | 0 => 603794896 | _ => 0)
    | 1 => (fun j => match j.val with | 0 => 1450000 | 1 => 500000000 | _ => 0)
    | 2 => (fun j => match j.val with | 2 => 1002971200000000 | _ => 0)
    | 3 => (fun j => match j.val with | 0 => (-499855220) | 1 => (-1800000) | 3 => 500006480 | _ => 0)
    | 4 => (fun j => match j.val with | 0 => (-27263170) | 1 => 50000 | 3 => (-50180) | 4 => 159792312 | _ => 0)
    | 5 => (fun j => match j.val with | 0 => 210709174 | 1 => 238850000 | 3 => (-249659860) | 4 => (-27621494) | 5 => 472961236 | _ => 0)
    | 6 => (fun j => match j.val with | 0 => 235175393 | 1 => (-236800000) | 3 => (-250447520) | 4 => 4311709 | 5 => (-106247986) | 6 => 367947621 | _ => 0)
    | 7 => (fun j => match j.val with | 0 => 9209030 | 1 => (-13300000) | 3 => 997880 | 4 => (-2260384) | 5 => (-1188107) | 6 => (-6052478) | 7 => 160446090 | _ => 0)
    | 8 => (fun j => match j.val with | 0 => (-249738465) | 1 => 229700000 | 3 => 250523080 | 4 => 107835 | 5 => 37915930 | 6 => (-289424430) | 7 => 66847545 | 8 => 331877825 | _ => 0)
    | _ => (fun j => match j.val with | 0 => (-216783922) | 1 => (-236450000) | 3 => 249601220 | 4 => (-49723558) | 5 => (-407398160) | 6 => 87932976 | 7 => (-33596543) | 8 => (-51838505) | 9 => 473732687 | _ => 0)

def Qmat_2 (i j : Fin 10) : Int :=
  if j.val ≤ i.val then Qlo_2 i j else Qlo_2 j i

theorem block_2_Q_symm (i j : Fin 10) : Qmat_2 i j = Qmat_2 j i := by
  unfold Qmat_2
  by_cases h1 : j.val ≤ i.val
  · by_cases h2 : i.val ≤ j.val
    · have hij : i = j := Fin.ext (by omega)
      subst hij; simp
    · simp [h1, h2]
  · have h2 : i.val ≤ j.val := by omega
    simp [h1, h2]

def block_2_QrowOk (r : Fin 10) : Prop :=
  allFin (r.val + 1) (fun j => decide (matBlockQ block_2 r ⟨j.val, Nat.lt_of_lt_of_le j.isLt (Nat.succ_le_of_lt r.isLt)⟩ = Qlo_2 r ⟨j.val, Nat.lt_of_lt_of_le j.isLt (Nat.succ_le_of_lt r.isLt)⟩)) = true

instance block_2_QrowOk_dec (r : Fin 10) : Decidable (block_2_QrowOk r) :=
  inferInstanceAs (Decidable (_ = true))

set_option maxRecDepth 500000 in
set_option maxHeartbeats 16000000 in
theorem block_2_Qchk_0 :
    checkRange block_2_QrowOk 0 10 (by omega) = true := by
  decide

theorem block_2_Qrow_all (r : Fin 10) : block_2_QrowOk r := by
  have hrLt := r.isLt
  exact checkRange_sound block_2_QrowOk 0 10 (by omega) block_2_Qchk_0 r (by omega) (by omega)

theorem block_2_Q_eq_lo (i j : Fin 10) (hji : j.val ≤ i.val) : matBlockQ block_2 i j = Qlo_2 i j := by
  have hr := block_2_Qrow_all i
  have hj := of_decide_eq_true ((allFin_true_iff.mp hr) ⟨j.val, by omega⟩)
  have hfin : (⟨j.val, Nat.lt_of_lt_of_le (by omega : j.val < i.val + 1) (Nat.succ_le_of_lt i.isLt)⟩ : Fin 10) = j := Fin.ext rfl
  rwa [hfin] at hj

theorem block_2_Q_eq (i j : Fin 10) : matBlockQ block_2 i j = Qmat_2 i j := by
  unfold Qmat_2
  by_cases hji : j.val ≤ i.val
  · simp only [hji, ↓reduceIte]
    exact block_2_Q_eq_lo i j hji
  · simp only [hji, ↓reduceIte]
    rw [matBlockQ_symm block_2 i j]
    exact block_2_Q_eq_lo j i (by omega)

def fastTrace_2 (g : Fin 34) : Int :=
  sparseSymDot 10 Qmat_2 (entries_2 g)

theorem block_2_trace_eq (g : Fin 34) : matBlockTrace block_2 g = fastTrace_2 g := by
  unfold matBlockTrace fastTrace_2
  have hq : sumInt (fun i : Fin 10 => sumInt (fun j : Fin 10 => matBlockQ block_2 i j * sparseSymAt (entries_2 g) i.val j.val)) =
            sumInt (fun i : Fin 10 => sumInt (fun j : Fin 10 => Qmat_2 i j * sparseSymAt (entries_2 g) i.val j.val)) := by
    apply sumInt_congr; intro i
    apply sumInt_congr; intro j
    rw [block_2_Q_eq i j]
  change sumInt (fun i : Fin 10 => sumInt (fun j : Fin 10 => matBlockQ block_2 i j * sparseSymAt (entries_2 g) i.val j.val)) = _
  rw [hq]
  exact sumInt_sparseSymAt Qmat_2 block_2_Q_symm (entries_2 g)

def entries_3 : Fin 34 → List SE :=
  fun g => match g.val with
  | 0 => [SE.mk 0 0 4, SE.mk 1 1 4]
  | 1 => [SE.mk 0 1 6, SE.mk 0 2 6, SE.mk 1 2 6]
  | 2 => [SE.mk 0 2 (-6)]
  | 3 => [SE.mk 0 2 (-2), SE.mk 0 3 2, SE.mk 0 4 2, SE.mk 1 2 (-4), SE.mk 1 3 2, SE.mk 1 4 2, SE.mk 2 2 4]
  | 4 => [SE.mk 2 4 6]
  | 5 => [SE.mk 2 5 (-6)]
  | 6 => [SE.mk 0 1 (-2), SE.mk 0 4 (-2), SE.mk 1 4 (-2)]
  | 7 => [SE.mk 3 4 10]
  | 8 => [SE.mk 0 0 (-4), SE.mk 0 5 4]
  | 9 => [SE.mk 0 3 (-4), SE.mk 0 4 (-4), SE.mk 1 1 (-4)]
  | 10 => [SE.mk 1 2 2, SE.mk 1 4 (-2), SE.mk 2 3 2]
  | 11 => [SE.mk 2 3 2, SE.mk 2 4 2, SE.mk 3 4 2]
  | 12 => [SE.mk 3 5 (-4), SE.mk 4 5 (-4)]
  | 13 => [SE.mk 3 4 (-2)]
  | 15 => [SE.mk 0 2 2, SE.mk 0 3 2, SE.mk 1 5 2, SE.mk 2 4 (-2), SE.mk 2 5 2]
  | 16 => [SE.mk 2 3 (-2), SE.mk 2 5 (-2), SE.mk 3 4 (-2), SE.mk 4 5 2]
  | 17 => [SE.mk 3 3 (-4), SE.mk 4 5 (-4), SE.mk 5 5 (-4)]
  | 20 => [SE.mk 0 5 (-2), SE.mk 1 5 (-2), SE.mk 5 5 4]
  | 21 => [SE.mk 5 5 (-4)]
  | 22 => [SE.mk 0 3 (-2), SE.mk 1 3 (-2), SE.mk 1 4 2, SE.mk 3 3 4, SE.mk 4 4 4]
  | 23 => [SE.mk 2 2 (-36)]
  | 24 => [SE.mk 2 2 (-4), SE.mk 2 3 (-4), SE.mk 4 4 (-4)]
  | 25 => [SE.mk 0 4 2, SE.mk 3 5 2]
  | 29 => [SE.mk 4 5 2]
  | 30 => [SE.mk 3 5 (-2)]
  | 31 => [SE.mk 2 4 (-2), SE.mk 2 5 2, SE.mk 3 5 2]
  | 32 => [SE.mk 3 3 (-4)]
  | 33 => [SE.mk 4 4 (-4)]
  | _ => []

def block_3 : LdltMatBlock 34 where
  dim  := 6
  rank := 6
  D    := fun k => match k.val with | 0 => 5 | 1 => 125000000 | 2 => 1 | 3 => 1 | 4 => 16 | _ => 100000000
  L    := fun i => match i.val with
    | 0 => (fun k => match k.val with | 0 => (-3) | 1 => 2 | _ => 0)
    | 1 => (fun k => match k.val with | 0 => 4974 | 1 => 1 | 2 => 6253 | 3 => (-2434) | 4 => 2500 | _ => 0)
    | 2 => (fun k => match k.val with | 0 => 4970 | 1 => (-1) | 2 => 10000 | _ => 0)
    | 3 => (fun k => match k.val with | 0 => 10000 | _ => 0)
    | 4 => (fun k => match k.val with | 0 => 5025 | 1 => (-1) | 2 => (-6252) | 3 => 10000 | _ => 0)
    | _ => (fun k => match k.val with | 0 => 4989 | 1 => 1 | 2 => 2500 | 3 => 337 | 4 => 1249 | _ => 1)
  A    := fun g i j => sparseSymAt (entries_3 g) i.val j.val

set_option maxRecDepth 500000 in
set_option maxHeartbeats 8000000 in
theorem block_3_D_nonneg : ∀ k : Fin 6, 0 ≤ block_3.D k := by
  have h : allFin 6 (fun k => decide (0 ≤ block_3.D k)) = true := by decide
  intro k
  exact of_decide_eq_true ((allFin_true_iff.mp h) k)

def Qlo_3 : Fin 6 → Fin 6 → Int :=
  fun i => match i.val with
    | 0 => (fun j => match j.val with | 0 => 500000045 | _ => 0)
    | 1 => (fun j => match j.val with | 0 => 249925390 | 1 => 393727745 | _ => 0)
    | 2 => (fun j => match j.val with | 0 => (-250074550) | 1 => 61133900 | 2 => 348504500 | _ => 0)
    | 3 => (fun j => match j.val with | 0 => (-150000) | 1 => 248700000 | 2 => 248500000 | 3 => 500000000 | _ => 0)
    | 4 => (fun j => match j.val with | 0 => (-250075375) | 1 => (-63462006) | 2 => 187351250 | 3 => 251250000 | 4 => 390340629 | _ => 0)
    | _ => (fun j => match j.val with | 0 => 249925165 | 1 => 313848672 | 2 => 23976650 | 3 => 249450000 | 4 => (-11911375) | _ => 380774190)

def Qmat_3 (i j : Fin 6) : Int :=
  if j.val ≤ i.val then Qlo_3 i j else Qlo_3 j i

theorem block_3_Q_symm (i j : Fin 6) : Qmat_3 i j = Qmat_3 j i := by
  unfold Qmat_3
  by_cases h1 : j.val ≤ i.val
  · by_cases h2 : i.val ≤ j.val
    · have hij : i = j := Fin.ext (by omega)
      subst hij; simp
    · simp [h1, h2]
  · have h2 : i.val ≤ j.val := by omega
    simp [h1, h2]

def block_3_QrowOk (r : Fin 6) : Prop :=
  allFin (r.val + 1) (fun j => decide (matBlockQ block_3 r ⟨j.val, Nat.lt_of_lt_of_le j.isLt (Nat.succ_le_of_lt r.isLt)⟩ = Qlo_3 r ⟨j.val, Nat.lt_of_lt_of_le j.isLt (Nat.succ_le_of_lt r.isLt)⟩)) = true

instance block_3_QrowOk_dec (r : Fin 6) : Decidable (block_3_QrowOk r) :=
  inferInstanceAs (Decidable (_ = true))

set_option maxRecDepth 500000 in
set_option maxHeartbeats 16000000 in
theorem block_3_Qchk_0 :
    checkRange block_3_QrowOk 0 6 (by omega) = true := by
  decide

theorem block_3_Qrow_all (r : Fin 6) : block_3_QrowOk r := by
  have hrLt := r.isLt
  exact checkRange_sound block_3_QrowOk 0 6 (by omega) block_3_Qchk_0 r (by omega) (by omega)

theorem block_3_Q_eq_lo (i j : Fin 6) (hji : j.val ≤ i.val) : matBlockQ block_3 i j = Qlo_3 i j := by
  have hr := block_3_Qrow_all i
  have hj := of_decide_eq_true ((allFin_true_iff.mp hr) ⟨j.val, by omega⟩)
  have hfin : (⟨j.val, Nat.lt_of_lt_of_le (by omega : j.val < i.val + 1) (Nat.succ_le_of_lt i.isLt)⟩ : Fin 6) = j := Fin.ext rfl
  rwa [hfin] at hj

theorem block_3_Q_eq (i j : Fin 6) : matBlockQ block_3 i j = Qmat_3 i j := by
  unfold Qmat_3
  by_cases hji : j.val ≤ i.val
  · simp only [hji, ↓reduceIte]
    exact block_3_Q_eq_lo i j hji
  · simp only [hji, ↓reduceIte]
    rw [matBlockQ_symm block_3 i j]
    exact block_3_Q_eq_lo j i (by omega)

def fastTrace_3 (g : Fin 34) : Int :=
  sparseSymDot 6 Qmat_3 (entries_3 g)

theorem block_3_trace_eq (g : Fin 34) : matBlockTrace block_3 g = fastTrace_3 g := by
  unfold matBlockTrace fastTrace_3
  have hq : sumInt (fun i : Fin 6 => sumInt (fun j : Fin 6 => matBlockQ block_3 i j * sparseSymAt (entries_3 g) i.val j.val)) =
            sumInt (fun i : Fin 6 => sumInt (fun j : Fin 6 => Qmat_3 i j * sparseSymAt (entries_3 g) i.val j.val)) := by
    apply sumInt_congr; intro i
    apply sumInt_congr; intro j
    rw [block_3_Q_eq i j]
  change sumInt (fun i : Fin 6 => sumInt (fun j : Fin 6 => matBlockQ block_3 i j * sparseSymAt (entries_3 g) i.val j.val)) = _
  rw [hq]
  exact sumInt_sparseSymAt Qmat_3 block_3_Q_symm (entries_3 g)

def entries_4 : Fin 34 → List SE :=
  fun g => match g.val with
  | 1 => [SE.mk 0 0 6, SE.mk 0 1 3, SE.mk 1 1 6]
  | 2 => [SE.mk 0 2 3, SE.mk 1 2 3, SE.mk 2 2 6]
  | 3 => [SE.mk 0 3 1, SE.mk 0 4 1, SE.mk 0 5 1, SE.mk 0 6 1, SE.mk 0 7 1, SE.mk 0 8 1, SE.mk 1 3 1, SE.mk 1 4 1, SE.mk 1 5 1, SE.mk 1 6 1, SE.mk 1 7 1, SE.mk 1 8 1]
  | 4 => [SE.mk 0 9 3, SE.mk 1 2 3, SE.mk 2 9 3, SE.mk 3 7 3, SE.mk 4 8 3, SE.mk 5 6 3]
  | 5 => [SE.mk 0 2 3, SE.mk 1 9 3, SE.mk 2 9 3]
  | 6 => [SE.mk 3 3 2, SE.mk 3 7 1, SE.mk 4 4 2, SE.mk 4 8 1, SE.mk 5 5 2, SE.mk 5 6 1, SE.mk 6 6 2, SE.mk 7 7 2, SE.mk 8 8 2]
  | 7 => [SE.mk 3 8 5, SE.mk 4 6 5, SE.mk 5 7 5]
  | 9 => [SE.mk 2 3 2, SE.mk 2 4 2, SE.mk 2 5 2, SE.mk 2 6 2, SE.mk 2 7 2, SE.mk 2 8 2]
  | 10 => [SE.mk 0 10 1, SE.mk 0 11 1, SE.mk 0 12 1, SE.mk 1 3 1, SE.mk 1 4 1, SE.mk 1 5 1, SE.mk 2 6 1, SE.mk 2 7 1, SE.mk 2 8 1, SE.mk 2 10 1, SE.mk 2 11 1, SE.mk 2 12 1, SE.mk 3 6 1, SE.mk 4 7 1, SE.mk 5 8 1]
  | 11 => [SE.mk 0 13 1, SE.mk 0 14 1, SE.mk 0 15 1, SE.mk 1 6 1, SE.mk 1 7 1, SE.mk 1 8 1, SE.mk 2 3 1, SE.mk 2 4 1, SE.mk 2 5 1, SE.mk 2 13 1, SE.mk 2 14 1, SE.mk 2 15 1, SE.mk 3 4 1, SE.mk 3 5 1, SE.mk 4 5 1, SE.mk 6 7 1, SE.mk 6 8 1, SE.mk 7 8 1]
  | 12 => [SE.mk 3 9 2, SE.mk 4 9 2, SE.mk 5 9 2, SE.mk 6 9 2, SE.mk 7 9 2, SE.mk 8 9 2]
  | 13 => [SE.mk 3 13 1, SE.mk 3 14 1, SE.mk 4 14 1, SE.mk 4 15 1, SE.mk 5 13 1, SE.mk 5 15 1, SE.mk 6 9 1, SE.mk 6 12 1, SE.mk 7 9 1, SE.mk 7 10 1, SE.mk 8 9 1, SE.mk 8 11 1, SE.mk 9 10 1, SE.mk 9 11 1, SE.mk 9 12 1, SE.mk 10 11 1, SE.mk 10 12 1, SE.mk 11 12 1]
  | 14 => [SE.mk 0 9 3, SE.mk 1 9 3, SE.mk 9 9 6]
  | 15 => [SE.mk 0 10 1, SE.mk 0 11 1, SE.mk 0 12 1, SE.mk 1 10 1, SE.mk 1 11 1, SE.mk 1 12 1, SE.mk 3 10 1, SE.mk 4 11 1, SE.mk 5 12 1, SE.mk 6 12 1, SE.mk 7 10 1, SE.mk 8 11 1]
  | 16 => [SE.mk 0 6 1, SE.mk 0 7 1, SE.mk 0 8 1, SE.mk 1 13 1, SE.mk 1 14 1, SE.mk 1 15 1, SE.mk 3 10 1, SE.mk 3 11 1, SE.mk 4 11 1, SE.mk 4 12 1, SE.mk 5 10 1, SE.mk 5 12 1, SE.mk 6 13 1, SE.mk 7 14 1, SE.mk 8 15 1]
  | 17 => [SE.mk 3 14 2, SE.mk 4 15 2, SE.mk 5 13 2, SE.mk 6 13 2, SE.mk 7 14 2, SE.mk 8 15 2]
  | 18 => [SE.mk 2 10 1, SE.mk 2 11 1, SE.mk 2 12 1, SE.mk 2 13 1, SE.mk 2 14 1, SE.mk 2 15 1, SE.mk 10 11 1, SE.mk 10 12 1, SE.mk 10 14 1, SE.mk 11 12 1, SE.mk 11 15 1, SE.mk 12 13 1]
  | 19 => [SE.mk 9 10 1, SE.mk 9 11 1, SE.mk 9 12 1, SE.mk 9 13 1, SE.mk 9 14 1, SE.mk 9 15 1, SE.mk 10 15 1, SE.mk 11 13 1, SE.mk 12 14 1, SE.mk 13 14 1, SE.mk 13 15 1, SE.mk 14 15 1]
  | 22 => [SE.mk 3 4 1, SE.mk 3 5 1, SE.mk 3 6 1, SE.mk 3 8 1, SE.mk 4 5 1, SE.mk 4 6 1, SE.mk 4 7 1, SE.mk 5 7 1, SE.mk 5 8 1, SE.mk 6 7 1, SE.mk 6 8 1, SE.mk 7 8 1]
  | 23 => [SE.mk 0 1 18]
  | 24 => [SE.mk 0 3 2, SE.mk 0 4 2, SE.mk 0 5 2, SE.mk 1 10 2, SE.mk 1 11 2, SE.mk 1 12 2, SE.mk 6 10 2, SE.mk 7 11 2, SE.mk 8 12 2]
  | 25 => [SE.mk 3 12 1, SE.mk 4 10 1, SE.mk 5 11 1, SE.mk 6 11 1, SE.mk 7 12 1, SE.mk 8 10 1, SE.mk 10 10 2, SE.mk 11 11 2, SE.mk 12 12 2]
  | 26 => [SE.mk 3 9 1, SE.mk 4 9 1, SE.mk 5 9 1, SE.mk 6 15 1, SE.mk 7 13 1, SE.mk 8 14 1, SE.mk 9 13 1, SE.mk 9 14 1, SE.mk 9 15 1, SE.mk 10 14 1, SE.mk 10 15 1, SE.mk 11 13 1, SE.mk 11 15 1, SE.mk 12 13 1, SE.mk 12 14 1]
  | 27 => [SE.mk 13 14 6, SE.mk 13 15 6, SE.mk 14 15 6]
  | 29 => [SE.mk 3 15 1, SE.mk 4 13 1, SE.mk 5 14 1, SE.mk 6 11 1, SE.mk 7 12 1, SE.mk 8 10 1, SE.mk 10 13 1, SE.mk 11 14 1, SE.mk 12 15 1]
  | 30 => [SE.mk 3 15 1, SE.mk 4 13 1, SE.mk 5 14 1, SE.mk 6 14 1, SE.mk 7 15 1, SE.mk 8 13 1, SE.mk 13 13 2, SE.mk 14 14 2, SE.mk 15 15 2]
  | 31 => [SE.mk 0 13 1, SE.mk 0 14 1, SE.mk 0 15 1, SE.mk 1 13 1, SE.mk 1 14 1, SE.mk 1 15 1, SE.mk 3 13 1, SE.mk 4 14 1, SE.mk 5 15 1, SE.mk 6 15 1, SE.mk 7 13 1, SE.mk 8 14 1]
  | 32 => [SE.mk 3 11 2, SE.mk 4 12 2, SE.mk 5 10 2, SE.mk 6 10 2, SE.mk 7 11 2, SE.mk 8 12 2]
  | 33 => [SE.mk 3 12 2, SE.mk 4 10 2, SE.mk 5 11 2, SE.mk 6 14 2, SE.mk 7 15 2, SE.mk 8 13 2, SE.mk 10 13 2, SE.mk 11 14 2, SE.mk 12 15 2]
  | _ => []

def block_4 : LdltMatBlock 34 where
  dim  := 16
  rank := 15
  D    := fun k => match k.val with | 0 => 12355184 | 1 => 12073856 | 2 => 11692537 | 3 => 450451584 | 4 => 5766138 | 5 => 5355646 | 6 => 4646388 | 7 => 4906456 | 8 => 920250 | 9 => 57 | 10 => 17 | 11 => 17 | 12 => 17 | 13 => 1 | _ => 1
  L    := fun i => match i.val with
    | 0 => (fun k => match k.val with | 0 => 683 | 1 => 805 | 2 => 979 | 3 => (-1250) | 9 => 2 | 10 => 1 | 11 => 1 | 12 => 1 | 13 => (-101) | 14 => 10000 | _ => 0)
    | 1 => (fun k => match k.val with | 0 => 683 | 1 => 805 | 2 => 979 | 3 => (-1250) | 9 => 4993 | 10 => 2723 | 11 => 2999 | 12 => 3329 | 13 => 10000 | _ => 0)
    | 2 => (fun k => match k.val with | 0 => (-683) | 1 => (-805) | 2 => (-979) | 3 => 1250 | _ => 0)
    | 3 => (fun k => match k.val with | 0 => 956 | 1 => (-82) | 2 => (-636) | 4 => 1152 | 5 => 800 | 6 => (-1253) | 7 => (-2500) | 8 => (-9998) | 9 => 8332 | 10 => (-919) | 11 => (-992) | 12 => 10000 | _ => 0)
    | 4 => (fun k => match k.val with | 0 => (-731) | 1 => 865 | 2 => (-195) | 4 => 436 | 5 => (-1584) | 6 => 909 | 7 => (-2500) | 8 => 9998 | 9 => (-1666) | 10 => 10000 | _ => 0)
    | 5 => (fun k => match k.val with | 0 => (-224) | 1 => (-783) | 2 => 830 | 4 => (-1588) | 5 => 784 | 6 => 344 | 7 => 5000 | _ => 0)
    | 6 => (fun k => match k.val with | 0 => (-224) | 1 => (-783) | 2 => 830 | 4 => (-1587) | 5 => 784 | 6 => 344 | 7 => 5000 | 8 => (-3) | 9 => (-1669) | 10 => (-904) | 11 => 10000 | _ => 0)
    | 7 => (fun k => match k.val with | 0 => 956 | 1 => (-82) | 2 => (-636) | 4 => 1152 | 5 => 800 | 6 => (-1253) | 7 => (-2501) | 8 => (-9997) | 9 => 10000 | _ => 0)
    | 8 => (fun k => match k.val with | 0 => (-732) | 1 => 865 | 2 => (-195) | 4 => 435 | 5 => (-1584) | 6 => 909 | 7 => (-2499) | 8 => 10000 | _ => 0)
    | 9 => (fun k => match k.val with | 0 => (-683) | 1 => (-805) | 2 => (-979) | 3 => 1250 | 9 => (-4997) | 10 => (-2725) | 11 => (-3001) | 12 => (-3332) | 13 => (-5416) | 14 => (-5409) | _ => 0)
    | 10 => (fun k => match k.val with | 0 => 10000 | _ => 0)
    | 11 => (fun k => match k.val with | 0 => (-1509) | 1 => 10000 | _ => 0)
    | 12 => (fun k => match k.val with | 0 => (-1509) | 1 => (-1777) | 2 => 10000 | _ => 0)
    | 13 => (fun k => match k.val with | 0 => (-222) | 1 => (-2687) | 2 => (-418) | 3 => 297 | 4 => (-2668) | 5 => 10000 | _ => 0)
    | 14 => (fun k => match k.val with | 0 => 105 | 1 => (-211) | 2 => (-2762) | 3 => 297 | 4 => 10000 | _ => 0)
    | _ => (fun k => match k.val with | 0 => (-2593) | 1 => (-293) | 2 => (-702) | 3 => 297 | 4 => (-2668) | 5 => (-3639) | 6 => 10000 | _ => 0)
  A    := fun g i j => sparseSymAt (entries_4 g) i.val j.val

set_option maxRecDepth 500000 in
set_option maxHeartbeats 8000000 in
theorem block_4_D_nonneg : ∀ k : Fin 15, 0 ≤ block_4.D k := by
  have h : allFin 15 (fun k => decide (0 ≤ block_4.D k)) = true := by decide
  intro k
  exact of_decide_eq_true ((allFin_true_iff.mp h) k)

def Qlo_4 : Fin 16 → Fin 16 → Int :=
  fun i => match i.val with
    | 0 => (fun j => match j.val with | 0 => 728625024828673 | _ => 0)
    | 1 => (fun j => match j.val with | 0 => 728624924531262 | 1 => 728626913177493 | _ => 0)
    | 2 => (fun j => match j.val with | 0 => (-728624924818193) | 1 => (-728624924818193) | 2 => 728624924818193 | _ => 0)
    | 3 => (fun j => match j.val with | 0 => (-9989472595) | 1 => (-7146450989) | 2 => 9990559956 | 3 => 157136597554557 | _ => 0)
    | 4 => (fun j => match j.val with | 0 => 6554202059 | 1 => 6542986717 | 2 => (-6554221983) | 3 => (-78546962678288) | 4 => 157109057612593 | _ => 0)
    | 5 => (fun j => match j.val with | 0 => 427934922 | 1 => 427934922 | 2 => (-427934922) | 3 => (-78565646166824) | 4 => (-78567935775786) | 5 => 157121109575684 | _ => 0)
    | 6 => (fun j => match j.val with | 0 => 427899288 | 1 => 420918789 | 2 => (-427934922) | 3 => (-78532348762312) | 4 => (-78593018906540) | 5 => 157111952948540 | 6 => 157104683039433 | _ => 0)
    | 7 => (fun j => match j.val with | 0 => (-9989419956) | 1 => (-7144549956) | 2 => 9990559956 | 3 => 157138724121664 | 4 => (-78525498045404) | 5 => (-78590178446824) | 6 => (-78556887968098) | 7 => 157142746188870 | _ => 0)
    | 8 => (fun j => match j.val with | 0 => (-1884368689) | 1 => (-1884368689) | 2 => 1884368689 | 3 => (-78595136830784) | 4 => 157119852188237 | 5 => (-78531479307426) | 6 => (-78556578537396) | 7 => (-78573673097240) | 8 => 157132531679351 | _ => 0)
    | 9 => (fun j => match j.val with | 0 => (-728624979084821) | 1 => (-728626868840224) | 2 => 728624924818193 | 3 => 7144106267 | 4 => (-6542946869) | 5 => (-427934922) | 6 => (-420847521) | 7 => 7142269956 | 8 => 1884368689 | 9 => 728626874774493 | _ => 0)
    | 10 => (fun j => match j.val with | 0 => 84385906720000 | 1 => 84385906720000 | 2 => (-84385906720000) | 3 => 118115559040000 | 4 => (-90316395040000) | 5 => (-27675612160000) | 6 => (-27675612160000) | 7 => 118115559040000 | 8 => (-90439946880000) | 9 => (-84385906720000) | 10 => 1235518400000000 | _ => 0)
    | 11 => (fun j => match j.val with | 0 => 84460707475952 | 1 => 84460707475952 | 2 => (-84460707475952) | 3 => (-27724199779136) | 4 => 118067598411536 | 5 => (-90362042605056) | 6 => (-90362042605056) | 7 => (-27724199779136) | 8 => 118086242384192 | 9 => (-84460707475952) | 10 => (-186439726560000) | 11 => 1235519354737904 | _ => 0)
    | 12 => (fun j => match j.val with | 0 => 84464634005792 | 1 => 84464634005792 | 2 => (-84464634005792) | 3 => (-90428843325952) | 4 => (-27730487565344) | 5 => 118023761548640 | 6 => 118023761548640 | 7 => (-90428843325952) | 8 => (-27711843592688) | 9 => (-84464634005792) | 10 => (-186439726560000) | 11 => (-186418666382096) | 12 => 1235513419970928 | _ => 0)
    | 13 => (fun j => match j.val with | 0 => (-200004534178358) | 1 => (-200004534178358) | 2 => 200004534178358 | 3 => 28269288429624 | 4 => (-116645518652746) | 5 => 88378374852740 | 6 => 88362990796556 | 7 => 28269288429624 | 8 => (-116627391745714) | 9 => 200004534178358 | 10 => (-27428508480000) | 11 => (-320285548790368) | 12 => 12914392824576 | 13 => 706167891425476 | _ => 0)
    | 14 => (fun j => match j.val with | 0 => (-200011500013246) | 1 => (-200011500013246) | 2 => 200011500013246 | 3 => 88414509641816 | 4 => 28285863207070 | 5 => (-116666780767372) | 6 => (-116609119387372) | 7 => 88414509641816 | 8 => 28226904532750 | 9 => 200011500013246 | 10 => 12972943200000 | 11 => (-27433453288880) | 12 => (-320378432983248) | 13 => (-94050099182700) | 14 => 706219642049460 | _ => 0)
    | _ => (fun j => match j.val with | 0 => (-199995005811482) | 1 => (-199995005811482) | 2 => 199995005811482 | 3 => (-116649918614520) | 4 => 88358678751354 | 5 => 28267411032028 | 6 => 28252026975844 | 7 => (-116649918614520) | 8 => 88406099799650 | 9 => 199995005811482 | 10 => (-320369921120000) | 11 => 12967423017008 | 12 => (-27451402704176) | 13 => (-94064550567940) | 14 => (-94053179629028) | _ => 706209107180242)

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

def fastTrace_4 (g : Fin 34) : Int :=
  sparseSymDot 16 Qmat_4 (entries_4 g)

theorem block_4_trace_eq (g : Fin 34) : matBlockTrace block_4 g = fastTrace_4 g := by
  unfold matBlockTrace fastTrace_4
  have hq : sumInt (fun i : Fin 16 => sumInt (fun j : Fin 16 => matBlockQ block_4 i j * sparseSymAt (entries_4 g) i.val j.val)) =
            sumInt (fun i : Fin 16 => sumInt (fun j : Fin 16 => Qmat_4 i j * sparseSymAt (entries_4 g) i.val j.val)) := by
    apply sumInt_congr; intro i
    apply sumInt_congr; intro j
    rw [block_4_Q_eq i j]
  change sumInt (fun i : Fin 16 => sumInt (fun j : Fin 16 => matBlockQ block_4 i j * sparseSymAt (entries_4 g) i.val j.val)) = _
  rw [hq]
  exact sumInt_sparseSymAt Qmat_4 block_4_Q_symm (entries_4 g)

def entries_5 : Fin 34 → List SE :=
  fun g => match g.val with
  | 3 => [SE.mk 4 4 4]
  | 4 => [SE.mk 0 4 6]
  | 5 => [SE.mk 0 5 6, SE.mk 1 5 6]
  | 6 => [SE.mk 1 4 2, SE.mk 4 5 4]
  | 7 => [SE.mk 2 4 10]
  | 8 => [SE.mk 1 1 4, SE.mk 1 5 4, SE.mk 5 5 12]
  | 9 => [SE.mk 4 4 4]
  | 10 => [SE.mk 4 6 4]
  | 11 => [SE.mk 3 4 2, SE.mk 4 7 4]
  | 12 => [SE.mk 0 0 4, SE.mk 0 1 4, SE.mk 0 5 4, SE.mk 4 4 4, SE.mk 5 5 4]
  | 13 => [SE.mk 0 4 2, SE.mk 0 6 2, SE.mk 0 7 2, SE.mk 3 6 2, SE.mk 4 6 2, SE.mk 6 7 2]
  | 14 => [SE.mk 0 8 6, SE.mk 0 9 6, SE.mk 8 9 6]
  | 15 => [SE.mk 1 6 2, SE.mk 4 5 2, SE.mk 5 6 2, SE.mk 6 6 4]
  | 16 => [SE.mk 1 4 2, SE.mk 3 6 2, SE.mk 4 7 2, SE.mk 5 6 2, SE.mk 5 7 2]
  | 17 => [SE.mk 1 7 4, SE.mk 3 3 4, SE.mk 4 5 4, SE.mk 5 7 4]
  | 18 => [SE.mk 1 9 2, SE.mk 3 8 2, SE.mk 5 6 2, SE.mk 5 7 2, SE.mk 6 7 2, SE.mk 6 8 2, SE.mk 6 9 2]
  | 19 => [SE.mk 0 2 2, SE.mk 0 3 2, SE.mk 0 8 2, SE.mk 2 3 2, SE.mk 2 6 2, SE.mk 2 7 2, SE.mk 2 9 2, SE.mk 6 7 2, SE.mk 7 8 2, SE.mk 7 9 2]
  | 20 => [SE.mk 1 8 2, SE.mk 1 9 2, SE.mk 5 8 4, SE.mk 5 9 4, SE.mk 8 8 4, SE.mk 8 9 2, SE.mk 9 9 4]
  | 21 => [SE.mk 1 2 4, SE.mk 2 2 4, SE.mk 2 5 4, SE.mk 2 8 4, SE.mk 2 9 4, SE.mk 5 8 4, SE.mk 9 9 4]
  | 22 => [SE.mk 4 8 4, SE.mk 4 9 4]
  | 24 => [SE.mk 4 6 4, SE.mk 6 6 4]
  | 25 => [SE.mk 1 6 2, SE.mk 4 8 2, SE.mk 5 6 2, SE.mk 5 9 2, SE.mk 6 8 2, SE.mk 6 9 2]
  | 26 => [SE.mk 0 6 2, SE.mk 0 7 2, SE.mk 0 9 2, SE.mk 3 7 2, SE.mk 3 9 2, SE.mk 4 7 2, SE.mk 6 8 2, SE.mk 7 8 2]
  | 27 => [SE.mk 3 7 12, SE.mk 7 7 12]
  | 28 => [SE.mk 8 8 12, SE.mk 8 9 12, SE.mk 9 9 12]
  | 29 => [SE.mk 1 8 2, SE.mk 2 4 2, SE.mk 2 5 2, SE.mk 2 6 2, SE.mk 2 7 2, SE.mk 2 8 2, SE.mk 3 5 2, SE.mk 6 9 2, SE.mk 7 9 2]
  | 30 => [SE.mk 1 7 2, SE.mk 3 8 2, SE.mk 3 9 2, SE.mk 4 8 2, SE.mk 5 7 2, SE.mk 5 9 2, SE.mk 7 8 2, SE.mk 7 9 2, SE.mk 8 9 2]
  | 31 => [SE.mk 1 3 2, SE.mk 3 5 2, SE.mk 4 9 2, SE.mk 5 8 2, SE.mk 7 7 4, SE.mk 7 8 2, SE.mk 7 9 2]
  | 32 => [SE.mk 4 9 4, SE.mk 6 8 4, SE.mk 6 9 4, SE.mk 8 8 4]
  | 33 => [SE.mk 3 4 4, SE.mk 6 6 4, SE.mk 6 7 4, SE.mk 7 7 4]
  | _ => []

def block_5 : LdltMatBlock 34 where
  dim  := 10
  rank := 9
  D    := fun k => match k.val with | 0 => 11291825 | 1 => 9077529 | 2 => 5246477 | 3 => 3500706 | 4 => 24605500000000 | 5 => 56250000 | 6 => 1 | 7 => 16 | _ => 4
  L    := fun i => match i.val with
    | 0 => (fun k => match k.val with | 0 => (-155) | 1 => 380 | 2 => (-4701) | 3 => (-3265) | 4 => 2 | _ => 0)
    | 1 => (fun k => match k.val with | 0 => (-155) | 1 => 380 | 2 => (-4701) | 3 => (-3265) | 4 => 2 | 5 => 4 | _ => 0)
    | 2 => (fun k => match k.val with | 0 => (-999) | 1 => (-2301) | 2 => 10000 | _ => 0)
    | 3 => (fun k => match k.val with | 0 => 10000 | _ => 0)
    | 4 => (fun k => match k.val with | 7 => 1 | 8 => 5000 | _ => 0)
    | 5 => (fun k => match k.val with | 0 => (-155) | 1 => 380 | 2 => (-4701) | 3 => (-3265) | 4 => 2 | 5 => 2 | 6 => (-4) | 7 => 2500 | _ => 0)
    | 6 => (fun k => match k.val with | 0 => 186 | 1 => 10000 | _ => 0)
    | 7 => (fun k => match k.val with | 0 => (-2456) | 1 => (-3521) | 2 => 1152 | 3 => 10000 | _ => 0)
    | 8 => (fun k => match k.val with | 0 => 78 | 1 => (-190) | 2 => 2351 | 3 => 1633 | 4 => (-1) | 5 => (-1) | 6 => 10000 | _ => 0)
    | _ => (fun k => match k.val with | 0 => 78 | 1 => (-190) | 2 => 2351 | 3 => 1633 | 4 => (-1) | 5 => (-1) | 6 => (-9997) | 7 => (-1266) | _ => (-127))
  A    := fun g i j => sparseSymAt (entries_5 g) i.val j.val

set_option maxRecDepth 500000 in
set_option maxHeartbeats 8000000 in
theorem block_5_D_nonneg : ∀ k : Fin 9, 0 ≤ block_5.D k := by
  have h : allFin 9 (fun k => decide (0 ≤ block_5.D k)) = true := by decide
  intro k
  exact of_decide_eq_true ((allFin_true_iff.mp h) k)

def Qlo_5 : Fin 10 → Fin 10 → Int :=
  fun i => match i.val with
    | 0 => (fun j => match j.val with | 0 => 253266393962352 | _ => 0)
    | 1 => (fun j => match j.val with | 0 => 253266393962352 | 1 => 253267293962352 | _ => 0)
    | 2 => (fun j => match j.val with | 0 => (-252825610934895) | 1 => (-252825610934895) | 2 => 583978846762754 | _ => 0)
    | 3 => (fun j => match j.val with | 0 => (-17502328750000) | 1 => (-17502328750000) | 2 => (-112805331750000) | 3 => 1129182500000000 | _ => 0)
    | 4 => (fun j => match j.val with | 4 => 100000016 | _ => 0)
    | 5 => (fun j => match j.val with | 0 => 253266393962352 | 1 => 253266843962352 | 2 => (-252825610934895) | 3 => (-17502328750000) | 4 => 40000 | 5 => 253266718962368 | _ => 0)
    | 6 => (fun j => match j.val with | 0 => 34169066885250 | 1 => 34169066885250 | 2 => (-210972121460550) | 3 => 21002794500000 | 5 => 34169066885250 | 6 => 908143551977700 | _ => 0)
    | 7 => (fun j => match j.val with | 0 => (-150557600220724) | 1 => (-150557600220724) | 2 => 161688919598109 | 3 => (-277327222000000) | 5 => (-150557600220724) | 6 => (-324778082419200) | 7 => 537682916539097 | _ => 0)
    | 8 => (fun j => match j.val with | 0 => (-126652118844347) | 1 => (-126652343844347) | 2 => 126433397585860 | 3 => 8807623500000 | 5 => (-126652231384347) | 6 => (-17083483302900) | 7 => 75285459250014 | 8 => 63335681613511 | _ => 0)
    | _ => (fun j => match j.val with | 0 => (-126652118844347) | 1 => (-126652343844347) | 2 => 126433397585860 | 3 => 8807623500000 | 4 => (-2560256) | 5 => (-126652281944359) | 6 => (-17083483302900) | 7 => 75285459250014 | 8 => 63335481643511 | _ => 63335707262132)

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

def fastTrace_5 (g : Fin 34) : Int :=
  sparseSymDot 10 Qmat_5 (entries_5 g)

theorem block_5_trace_eq (g : Fin 34) : matBlockTrace block_5 g = fastTrace_5 g := by
  unfold matBlockTrace fastTrace_5
  have hq : sumInt (fun i : Fin 10 => sumInt (fun j : Fin 10 => matBlockQ block_5 i j * sparseSymAt (entries_5 g) i.val j.val)) =
            sumInt (fun i : Fin 10 => sumInt (fun j : Fin 10 => Qmat_5 i j * sparseSymAt (entries_5 g) i.val j.val)) := by
    apply sumInt_congr; intro i
    apply sumInt_congr; intro j
    rw [block_5_Q_eq i j]
  change sumInt (fun i : Fin 10 => sumInt (fun j : Fin 10 => matBlockQ block_5 i j * sparseSymAt (entries_5 g) i.val j.val)) = _
  rw [hq]
  exact sumInt_sparseSymAt Qmat_5 block_5_Q_symm (entries_5 g)

def entries_6 : Fin 34 → List SE :=
  fun g => match g.val with
  | 3 => [SE.mk 0 0 4]
  | 8 => [SE.mk 1 1 4]
  | 9 => [SE.mk 0 0 (-4)]
  | 12 => [SE.mk 0 0 (-4), SE.mk 1 1 (-4)]
  | 13 => [SE.mk 0 2 (-2), SE.mk 2 3 2]
  | 14 => [SE.mk 4 5 6]
  | 15 => [SE.mk 0 1 2, SE.mk 1 2 (-2), SE.mk 2 2 4]
  | 16 => [SE.mk 0 3 2, SE.mk 1 2 2, SE.mk 1 3 (-2)]
  | 17 => [SE.mk 0 1 (-4), SE.mk 1 3 4]
  | 18 => [SE.mk 1 2 (-2), SE.mk 1 3 2, SE.mk 2 3 (-2), SE.mk 2 4 2, SE.mk 2 5 (-2)]
  | 19 => [SE.mk 2 3 (-2), SE.mk 3 4 (-2), SE.mk 3 5 2]
  | 20 => [SE.mk 4 4 4, SE.mk 4 5 2, SE.mk 5 5 4]
  | 21 => [SE.mk 1 4 (-4), SE.mk 5 5 (-4)]
  | 24 => [SE.mk 0 2 4, SE.mk 2 2 (-4)]
  | 25 => [SE.mk 0 4 2, SE.mk 1 2 2, SE.mk 1 5 2, SE.mk 2 4 (-2), SE.mk 2 5 (-2)]
  | 26 => [SE.mk 0 3 (-2), SE.mk 2 4 (-2), SE.mk 3 4 2]
  | 27 => [SE.mk 3 3 (-12)]
  | 28 => [SE.mk 4 4 (-12), SE.mk 4 5 (-12), SE.mk 5 5 (-12)]
  | 29 => [SE.mk 2 5 2, SE.mk 3 5 (-2)]
  | 30 => [SE.mk 0 4 (-2), SE.mk 1 3 (-2), SE.mk 1 5 (-2), SE.mk 3 4 2, SE.mk 3 5 2, SE.mk 4 5 (-2)]
  | 31 => [SE.mk 0 5 2, SE.mk 1 4 2, SE.mk 3 3 4, SE.mk 3 4 (-2), SE.mk 3 5 (-2)]
  | 32 => [SE.mk 0 5 (-4), SE.mk 2 4 4, SE.mk 2 5 4, SE.mk 4 4 (-4)]
  | 33 => [SE.mk 2 2 (-4), SE.mk 2 3 4, SE.mk 3 3 (-4)]
  | _ => []

def block_6 : LdltMatBlock 34 where
  dim  := 6
  rank := 6
  D    := fun k => match k.val with | 0 => 15627973 | 1 => 8305302 | 2 => 102135488 | 3 => 111157200000000 | 4 => 200000000 | _ => 200000000
  L    := fun i => match i.val with
    | 0 => (fun k => match k.val with | 0 => 363 | 1 => 10000 | _ => 0)
    | 1 => (fun k => match k.val with | 5 => 1 | _ => 0)
    | 2 => (fun k => match k.val with | 0 => 10000 | _ => 0)
    | 3 => (fun k => match k.val with | 0 => 2150 | 1 => 212 | 2 => 2500 | _ => 0)
    | 4 => (fun k => match k.val with | 0 => (-237) | 1 => 809 | 2 => (-453) | 3 => 1 | 4 => 1 | _ => 0)
    | _ => (fun k => match k.val with | 0 => (-237) | 1 => 809 | 2 => (-453) | 3 => 1 | _ => 0)
  A    := fun g i j => sparseSymAt (entries_6 g) i.val j.val

set_option maxRecDepth 500000 in
set_option maxHeartbeats 8000000 in
theorem block_6_D_nonneg : ∀ k : Fin 6, 0 ≤ block_6.D k := by
  have h : allFin 6 (fun k => decide (0 ≤ block_6.D k)) = true := by decide
  intro k
  exact of_decide_eq_true ((allFin_true_iff.mp h) k)

def Qlo_6 : Fin 6 → Fin 6 → Int :=
  fun i => match i.val with
    | 0 => (fun j => match j.val with | 0 => 832589482374237 | _ => 0)
    | 1 => (fun j => match j.val with | 1 => 200000000 | _ => 0)
    | 2 => (fun j => match j.val with | 0 => 56729541990000 | 2 => 1562797300000000 | _ => 0)
    | 3 => (fun j => match j.val with | 0 => 29804091767850 | 2 => 336001419500000 | 3 => 710960378685588 | _ => 0)
    | 4 => (fun j => match j.val with | 0 => 65845403034837 | 2 => (-37038296010000) | 3 => (-122207248066734) | 4 => 138429991330691 | _ => 0)
    | _ => (fun j => match j.val with | 0 => 65845403034837 | 2 => (-37038296010000) | 3 => (-122207248066734) | 4 => 138429791330691 | 5 => 138429791330691 | _ => 0)

def Qmat_6 (i j : Fin 6) : Int :=
  if j.val ≤ i.val then Qlo_6 i j else Qlo_6 j i

theorem block_6_Q_symm (i j : Fin 6) : Qmat_6 i j = Qmat_6 j i := by
  unfold Qmat_6
  by_cases h1 : j.val ≤ i.val
  · by_cases h2 : i.val ≤ j.val
    · have hij : i = j := Fin.ext (by omega)
      subst hij; simp
    · simp [h1, h2]
  · have h2 : i.val ≤ j.val := by omega
    simp [h1, h2]

def block_6_QrowOk (r : Fin 6) : Prop :=
  allFin (r.val + 1) (fun j => decide (matBlockQ block_6 r ⟨j.val, Nat.lt_of_lt_of_le j.isLt (Nat.succ_le_of_lt r.isLt)⟩ = Qlo_6 r ⟨j.val, Nat.lt_of_lt_of_le j.isLt (Nat.succ_le_of_lt r.isLt)⟩)) = true

instance block_6_QrowOk_dec (r : Fin 6) : Decidable (block_6_QrowOk r) :=
  inferInstanceAs (Decidable (_ = true))

set_option maxRecDepth 500000 in
set_option maxHeartbeats 16000000 in
theorem block_6_Qchk_0 :
    checkRange block_6_QrowOk 0 6 (by omega) = true := by
  decide

theorem block_6_Qrow_all (r : Fin 6) : block_6_QrowOk r := by
  have hrLt := r.isLt
  exact checkRange_sound block_6_QrowOk 0 6 (by omega) block_6_Qchk_0 r (by omega) (by omega)

theorem block_6_Q_eq_lo (i j : Fin 6) (hji : j.val ≤ i.val) : matBlockQ block_6 i j = Qlo_6 i j := by
  have hr := block_6_Qrow_all i
  have hj := of_decide_eq_true ((allFin_true_iff.mp hr) ⟨j.val, by omega⟩)
  have hfin : (⟨j.val, Nat.lt_of_lt_of_le (by omega : j.val < i.val + 1) (Nat.succ_le_of_lt i.isLt)⟩ : Fin 6) = j := Fin.ext rfl
  rwa [hfin] at hj

theorem block_6_Q_eq (i j : Fin 6) : matBlockQ block_6 i j = Qmat_6 i j := by
  unfold Qmat_6
  by_cases hji : j.val ≤ i.val
  · simp only [hji, ↓reduceIte]
    exact block_6_Q_eq_lo i j hji
  · simp only [hji, ↓reduceIte]
    rw [matBlockQ_symm block_6 i j]
    exact block_6_Q_eq_lo j i (by omega)

def fastTrace_6 (g : Fin 34) : Int :=
  sparseSymDot 6 Qmat_6 (entries_6 g)

theorem block_6_trace_eq (g : Fin 34) : matBlockTrace block_6 g = fastTrace_6 g := by
  unfold matBlockTrace fastTrace_6
  have hq : sumInt (fun i : Fin 6 => sumInt (fun j : Fin 6 => matBlockQ block_6 i j * sparseSymAt (entries_6 g) i.val j.val)) =
            sumInt (fun i : Fin 6 => sumInt (fun j : Fin 6 => Qmat_6 i j * sparseSymAt (entries_6 g) i.val j.val)) := by
    apply sumInt_congr; intro i
    apply sumInt_congr; intro j
    rw [block_6_Q_eq i j]
  change sumInt (fun i : Fin 6 => sumInt (fun j : Fin 6 => matBlockQ block_6 i j * sparseSymAt (entries_6 g) i.val j.val)) = _
  rw [hq]
  exact sumInt_sparseSymAt Qmat_6 block_6_Q_symm (entries_6 g)

def certBlocks : List (LdltMatBlock 34) := [block_0, block_1, block_2, block_3, block_4, block_5, block_6]

theorem certBlocks_D_nonneg : ∀ b ∈ certBlocks, ∀ k : Fin b.rank, 0 ≤ b.D k := by
  intro b hb
  simp only [certBlocks, List.mem_cons, List.not_mem_nil, or_false] at hb

  rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl

  · exact block_0_D_nonneg

  · exact block_1_D_nonneg

  · exact block_2_D_nonneg

  · exact block_3_D_nonneg

  · exact block_4_D_nonneg

  · exact block_5_D_nonneg

  · exact block_6_D_nonneg

def fastTotalTrace (g : Fin 34) : Int :=
  (fastTrace_0 g + (fastTrace_1 g + (fastTrace_2 g + (fastTrace_3 g + (fastTrace_4 g + (fastTrace_5 g + (fastTrace_6 g + 0)))))))

theorem sumMatBlockTrace_eq (g : Fin 34) : sumMatBlockTrace certBlocks g = fastTotalTrace g := by
  simp only [certBlocks, sumMatBlockTrace, fastTotalTrace, block_0_trace_eq, block_1_trace_eq, block_2_trace_eq, block_3_trace_eq, block_4_trace_eq, block_5_trace_eq, block_6_trace_eq]

def slackOk (x : Fin 34) : Prop :=
  fastTotalTrace x ≤ 450141001204061 * 12 - certObj x

instance slackOk_dec (x : Fin 34) : Decidable (slackOk x) :=
  inferInstanceAs (Decidable (_ ≤ _))

set_option maxRecDepth 500000 in
set_option maxHeartbeats 16000000 in
theorem slack_chk_0 :
    checkRange slackOk 0 17 (by omega) = true := by
  decide

set_option maxRecDepth 500000 in
set_option maxHeartbeats 16000000 in
theorem slack_chk_17 :
    checkRange slackOk 17 17 (by omega) = true := by
  decide

theorem tourn5_t11_3over8_slack (g : Fin 34) :
    sumMatBlockTrace certBlocks g ≤ 450141001204061 * 12 - certObj g := by
  rw [sumMatBlockTrace_eq g]
  have hgLt := g.isLt
  by_cases h0 : g.val < 17
  · exact checkRange_sound slackOk 0 17 (by omega) slack_chk_0 g (by omega) h0
  exact checkRange_sound slackOk 17 17 (by omega) slack_chk_17 g (by omega) (by omega)

theorem tourn5_t11_3over8_bound {α : Type u} [OrderedCommRing α]
    (p : Fin 34 → α)
    (hp : ∀ g : Fin 34, OrderedCommRing.le OrderedCommRing.zero (p g))
    (hgram : ∀ b ∈ certBlocks, IsGramPSD b p) :
    OrderedCommRing.le
      (sumRing (fun g => OrderedCommRing.mul (p g) (rIntCast (certObj g))))
      (OrderedCommRing.mul (rIntCast (450141001204061 * 12)) (sumRing p)) :=
  sdp_gram_upper_bound 450141001204061 12 certObj certBlocks certBlocks_D_nonneg tourn5_t11_3over8_slack p hp hgram

end GodelAscension.FlagSDP_R2_Tourn5_T11_ThreeEighths_N6
