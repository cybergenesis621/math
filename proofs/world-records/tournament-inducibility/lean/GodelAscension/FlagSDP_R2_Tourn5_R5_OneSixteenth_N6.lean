/-
  AUTONOMOUSLY COMPILED BY GODEL-ASCENSION ROUND 2 (0-LLM, O(nnz) Sparse CoreKernel Compiler)
  Certificate kind: ldlt_gram (precomputed-Q + O(nnz) sparseSymDot + chunked decide) | G=34, B=12502657048127, denom=72, blocks=7
  Target rational bound: 12502657048127/200000000000000
  Theory: t5_6_n6_rq
  Kernel guarantee: ZERO Mathlib, ZERO sorry, ZERO native_decide!
-/
import GodelAscension.CoreKernel

namespace GodelAscension.FlagSDP_R2_Tourn5_R5_OneSixteenth_N6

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
  fun g => match g.val with | 7 => 2400000000000000 | 19 => 2400000000000000 | 21 => 4800000000000000 | 29 => 2400000000000000 | _ => 0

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
  D    := fun k => match k.val with | 0 => 456348 | 1 => 422004 | 2 => 226720 | 3 => 184444 | 4 => 140068 | 5 => 82000 | 6 => 2594400000000 | _ => 4
  L    := fun i => match i.val with
    | 0 => (fun k => match k.val with | 0 => (-115) | 1 => (-2858) | 2 => 462 | 3 => (-2696) | 4 => 10000 | _ => 0)
    | 1 => (fun k => match k.val with | 0 => 321 | 1 => (-5293) | 2 => 10000 | _ => 0)
    | 2 => (fun k => match k.val with | 0 => 691 | 1 => 10000 | _ => 0)
    | 3 => (fun k => match k.val with | 0 => 10000 | _ => 0)
    | 4 => (fun k => match k.val with | 0 => (-506) | 1 => (-2353) | 2 => (-5000) | 7 => (-4011) | _ => 0)
    | 5 => (fun k => match k.val with | 0 => 1506 | 1 => 5338 | 2 => (-1119) | 3 => (-1621) | 4 => (-5781) | 5 => (-1497) | 6 => 1 | _ => 0)
    | 6 => (fun k => match k.val with | 0 => (-1944) | 1 => 799 | 2 => 303 | 3 => (-4490) | 4 => 2230 | 5 => 10000 | _ => 0)
    | 7 => (fun k => match k.val with | 0 => 330 | 1 => (-1359) | 2 => 1190 | 3 => 10000 | _ => 0)
    | 8 => (fun k => match k.val with | 0 => (-1506) | 1 => (-5338) | 2 => 1119 | 3 => 1621 | 4 => 5781 | 5 => 1497 | 6 => (-1) | _ => 10000)
    | _ => (fun k => match k.val with | 0 => (-4942) | 1 => 1429 | 2 => (-231) | 3 => 1348 | 4 => (-5000) | 7 => 3128 | _ => 0)
  A    := fun g i j => sparseSymAt (entries_0 g) i.val j.val

set_option maxRecDepth 500000 in
set_option maxHeartbeats 8000000 in
theorem block_0_D_nonneg : ∀ k : Fin 8, 0 ≤ block_0.D k := by
  have h : allFin 8 (fun k => decide (0 ≤ block_0.D k)) = true := by decide
  intro k
  exact of_decide_eq_true ((allFin_true_iff.mp h) k)

def Qlo_0 : Fin 10 → Fin 10 → Int :=
  fun i => match i.val with
    | 0 => (fun j => match j.val with | 0 => 18848840827340 | _ => 0)
    | 1 => (fun j => match j.val with | 0 => 7414421091156 | 1 => 34541822895664 | _ => 0)
    | 2 => (fun j => match j.val with | 0 => (-12097138013820) | 1 => (-22235448713772) | 2 => 42418297499388 | _ => 0)
    | 3 => (fun j => match j.val with | 0 => (-524800200000) | 1 => 1464877080000 | 2 => 3153364680000 | 3 => 45634800000000 | _ => 0)
    | 4 => (fun j => match j.val with | 0 => 2340755417616 | 1 => (-6154303924532) | 2 => (-10089314372808) | 3 => (-2309120880000) | 4 => 8121377013448 | _ => 0)
    | 5 => (fun j => match j.val with | 0 => (-13925609834392) | 1 => (-14239701675888) | 2 => 23001470240808 | 3 => 6872600880000 | 4 => (-4379757953784) | 5 => 21287471031376 | _ => 0)
    | 6 => (fun j => match j.val with | 0 => 4526313324392 | 1 => (-1382510574780) | 2 => 2758797866208 | 3 => (-8871405120000) | 4 => (-687975055116) | 5 => (-1303839299944) | 6 => 14629777509012 | _ => 0)
    | 7 => (fun j => match j.val with | 0 => (-3226209704912) | 1 => 5781862630388 | 2 => (-5630973325560) | 3 => 1505948400000 | 4 => (-75731404132) | 5 => (-6126305371528) | 6 => (-8950772783924) | 7 => 19594545658724 | _ => 0)
    | 8 => (fun j => match j.val with | 0 => 13925609834392 | 1 => 14239701675888 | 2 => (-23001470240808) | 3 => (-6872600880000) | 4 => 4379597513784 | 5 => (-21287471031376) | 6 => 1303839299944 | 7 => 6126305371528 | 8 => 21287871031376 | _ => 0)
    | _ => (fun j => match j.val with | 0 => (-9162046553680) | 1 => (-4439575841724) | 2 => 4472044335144 | 3 => (-22552718160000) | 4 => (-15982910484) | 5 => 3526848107240 | 6 => 2172102327548 | 7 => 860205949876 | 8 => (-3526722987240) | _ => 15856293858468)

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
  D    := fun k => match k.val with | 0 => 1076180 | 1 => 418944 | 2 => 359600 | 3 => 335628 | 4 => 3198200 | _ => 2458000000000
  L    := fun i => match i.val with
    | 0 => (fun k => match k.val with | 0 => (-475) | 1 => (-84) | 2 => (-923) | 3 => 520 | 4 => (-767) | _ => 1)
    | 1 => (fun k => match k.val with | 0 => (-282) | 1 => 920 | 2 => (-508) | 3 => 2947 | 4 => 2000 | _ => 0)
    | 2 => (fun k => match k.val with | 0 => 184 | 1 => 1155 | 2 => 10000 | _ => 0)
    | 3 => (fun k => match k.val with | 0 => (-274) | 1 => (-901) | 2 => 1429 | 3 => 10000 | _ => 0)
    | 4 => (fun k => match k.val with | 0 => 10000 | _ => 0)
    | _ => (fun k => match k.val with | 0 => 7526 | 1 => 10000 | _ => 0)
  A    := fun g i j => sparseSymAt (entries_1 g) i.val j.val

set_option maxRecDepth 500000 in
set_option maxHeartbeats 8000000 in
theorem block_1_D_nonneg : ∀ k : Fin 6, 0 ≤ block_1.D k := by
  have h : allFin 6 (fun k => decide (0 ≤ block_1.D k)) = true := by decide
  intro k
  exact of_decide_eq_true ((allFin_true_iff.mp h) k)

def Qlo_1 : Fin 6 → Fin 6 → Int :=
  fun i => match i.val with
    | 0 => (fun j => match j.val with | 0 => 4982342540764 | _ => 0)
    | 1 => (fun j => match j.val with | 0 => (-4111320022600) | 1 => 16240641229372 | _ => 0)
    | 2 => (fun j => match j.val with | 0 => (-3453812078880) | 1 => (-1437438933440) | 2 => 36555316919680 | _ => 0)
    | 3 => (fun j => match j.val with | 0 => 1442737251496 | 1 => 9365795228560 | 2 => 4648451140800 | 3 => 34718012391424 | _ => 0)
    | 4 => (fun j => match j.val with | 0 => (-5111855000000) | 1 => (-3034827600000) | 2 => 1980171200000 | 3 => (-2948733200000) | 4 => 107618000000000 | _ => 0)
    | _ => (fun j => match j.val with | 0 => (-4199095033000) | 1 => 1570273548240 | 2 => 6329080045120 | 3 => (-5993902046320) | 4 => 80993306800000 | _ => 102849962697680)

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
  rank := 8
  D    := fun k => match k.val with | 0 => 3431189 | 1 => 1298703 | 2 => 523451 | 3 => 308421 | 4 => 243233 | 5 => 204240 | 6 => 5418100000000 | _ => 1
  L    := fun i => match i.val with
    | 0 => (fun k => match k.val with | 0 => 485 | 1 => 157 | 2 => (-1776) | 3 => (-10000) | 7 => 10000 | _ => 0)
    | 1 => (fun k => match k.val with | 0 => (-3564) | 1 => 10000 | _ => 0)
    | 2 => (fun k => match k.val with | 0 => 10000 | _ => 0)
    | 3 => (fun k => match k.val with | 0 => (-485) | 1 => (-157) | 2 => 1776 | 3 => 10000 | _ => 0)
    | 4 => (fun k => match k.val with | 7 => (-1173) | _ => 0)
    | 5 => (fun k => match k.val with | 0 => 144 | 1 => (-505) | 2 => 780 | 3 => 3616 | 4 => (-2011) | 5 => (-1743) | 6 => (-1) | _ => (-2535))
    | 6 => (fun k => match k.val with | 0 => (-1549) | 1 => (-389) | 2 => (-4143) | 3 => 2378 | 4 => (-1194) | 5 => 10000 | _ => 0)
    | 7 => (fun k => match k.val with | 0 => (-825) | 1 => (-453) | 2 => (-3819) | 3 => (-1055) | 4 => 10000 | _ => 0)
    | 8 => (fun k => match k.val with | 0 => 946 | 1 => (-556) | 2 => 10000 | _ => 0)
    | _ => (fun k => match k.val with | 0 => (-144) | 1 => 505 | 2 => (-780) | 3 => (-3616) | 4 => 2011 | 5 => 1743 | 6 => 1 | _ => 0)
  A    := fun g i j => sparseSymAt (entries_2 g) i.val j.val

set_option maxRecDepth 500000 in
set_option maxHeartbeats 8000000 in
theorem block_2_D_nonneg : ∀ k : Fin 8, 0 ≤ block_2.D k := by
  have h : allFin 8 (fun k => decide (0 ≤ block_2.D k)) = true := by decide
  intro k
  exact of_decide_eq_true ((allFin_true_iff.mp h) k)

def Qlo_2 : Fin 10 → Fin 10 → Int :=
  fun i => match i.val with
    | 0 => (fun j => match j.val with | 0 => 33332369744148 | _ => 0)
    | 1 => (fun j => match j.val with | 0 => (-3891983724060) | 1 => 173453592072144 | _ => 0)
    | 2 => (fun j => match j.val with | 0 => 16641266650000 | 1 => (-122287575960000) | 2 => 343118900000000 | _ => 0)
    | 3 => (fun j => match j.val with | 0 => (-33332269744148) | 1 => 3891983724060 | 2 => (-16641266650000) | 3 => 33332269744148 | _ => 0)
    | 4 => (fun j => match j.val with | 0 => (-11730000) | 4 => 1375929 | _ => 0)
    | 5 => (fun j => match j.val with | 0 => (-11740988338875) | 1 => (-8319391243824) | 2 => 4940912160000 | 3 => 11740962988875 | 4 => 2973555 | 5 => 11775824908233 | _ => 0)
    | 6 => (fun j => match j.val with | 0 => (-6139763564836) | 1 => 13890390846204 | 2 => (-53149117610000) | 3 => 6139763564836 | 5 => (-2525579302059) | 6 => 39928914047303 | _ => 0)
    | 7 => (fun j => match j.val with | 0 => 5338901434656 | 1 => 4205600426700 | 2 => (-28307309250000) | 3 => (-5338901434656) | 5 => (-7737798503705) | 6 => 9217793174553 | 7 => 34902846570788 | _ => 0)
    | 8 => (fun j => match j.val with | 0 => (-7835592317186) | 1 => (-18789193365816) | 2 => 32459047940000 | 3 => 7835592317186 | 5 => 4914977918676 | 6 => (-26433592776254) | 7 => (-22341363417846) | 8 => 55817201785732 | _ => 0)
    | _ => (fun j => match j.val with | 0 => 11740962988875 | 1 => 8319391243824 | 2 => (-4940912160000) | 3 => (-11740962988875) | 5 => (-11775818482008) | 6 => 2525579302059 | 7 => 7737798503705 | 8 => (-4914977918676) | 9 => 11775818482008 | _ => 0)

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
  D    := fun k => match k.val with | 0 => 1066679 | 1 => 457109 | 2 => 313728 | 3 => 37931776 | 4 => 12187500000000 | _ => 100000000
  L    := fun i => match i.val with
    | 0 => (fun k => match k.val with | 0 => (-1034) | 1 => 880 | 2 => 506 | 3 => 625 | _ => 0)
    | 1 => (fun k => match k.val with | 0 => 212 | 1 => 281 | 2 => 985 | 3 => (-44) | 4 => 1 | _ => 1)
    | 2 => (fun k => match k.val with | 0 => (-2689) | 1 => 5315 | 2 => 10000 | _ => 0)
    | 3 => (fun k => match k.val with | 0 => 10000 | _ => 0)
    | 4 => (fun k => match k.val with | 0 => (-5994) | 1 => 10000 | _ => 0)
    | _ => (fun k => match k.val with | 0 => 212 | 1 => 281 | 2 => 985 | 3 => (-44) | 4 => 1 | _ => 0)
  A    := fun g i j => sparseSymAt (entries_3 g) i.val j.val

set_option maxRecDepth 500000 in
set_option maxHeartbeats 8000000 in
theorem block_3_D_nonneg : ∀ k : Fin 6, 0 ≤ block_3.D k := by
  have h : allFin 6 (fun k => decide (0 ≤ block_3.D k)) = true := by decide
  intro k
  exact of_decide_eq_true ((allFin_true_iff.mp h) k)

def Qlo_3 : Fin 6 → Fin 6 → Int :=
  fun i => match i.val with
    | 0 => (fun j => match j.val with | 0 => 16391857124732 | _ => 0)
    | 1 => (fun j => match j.val with | 0 => (-1007549324232) | 1 => 12649457271861 | _ => 0)
    | 2 => (fun j => match j.val with | 0 => 6691275920054 | 1 => 3164840383963 | 2 => 51998633236084 | _ => 0)
    | 3 => (fun j => match j.val with | 0 => (-11029460860000) | 1 => 2261359480000 | 2 => (-28682998310000) | 3 => 106667900000000 | _ => 0)
    | 4 => (fun j => match j.val with | 0 => 10633618039484 | 1 => (-70982582312) | 2 => 41487932537014 | 3 => (-63936739260000) | 4 => 84034581512444 | _ => 0)
    | _ => (fun j => match j.val with | 0 => (-1007549324232) | 1 => 12649357271861 | 2 => 3164840383963 | 3 => 2261359480000 | 4 => (-70982582312) | _ => 12649357271861)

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
  rank := 16
  D    := fun k => match k.val with | 0 => 3720781 | 1 => 5756688 | 2 => 1327546 | 3 => 1321865 | 4 => 1316881 | 5 => 4817112 | 6 => 817709 | 7 => 800872 | 8 => 19459825 | 9 => 56256500000000 | 10 => 9 | 11 => 9 | 12 => 36 | 13 => 7 | 14 => 7 | _ => 700000000
  L    := fun i => match i.val with
    | 0 => (fun k => match k.val with | 0 => 114 | 1 => 5000 | _ => 0)
    | 1 => (fun k => match k.val with | 0 => (-757) | 1 => (-2510) | 2 => 1711 | 3 => 1606 | 4 => 1513 | 5 => (-1835) | 6 => (-1601) | 7 => (-1869) | 8 => (-449) | 9 => 1 | _ => 0)
    | 2 => (fun k => match k.val with | 0 => (-1928) | 1 => (-1169) | 2 => (-371) | 3 => (-348) | 4 => (-328) | 5 => 5000 | _ => 0)
    | 3 => (fun k => match k.val with | 0 => (-553) | 1 => 26 | 2 => 4668 | 3 => 3387 | 4 => (-848) | 5 => (-282) | 6 => (-1435) | 7 => (-1675) | 8 => 2000 | _ => 0)
    | 4 => (fun k => match k.val with | 0 => (-553) | 1 => 26 | 2 => 3678 | 3 => (-572) | 4 => 4499 | 5 => (-282) | 6 => 10000 | _ => 0)
    | 5 => (fun k => match k.val with | 0 => (-553) | 1 => 26 | 2 => (-329) | 3 => 4710 | 4 => 3439 | 5 => (-282) | 6 => (-1435) | 7 => 10000 | _ => 0)
    | 6 => (fun k => match k.val with | 0 => (-322) | 1 => (-740) | 2 => (-654) | 3 => (-614) | 4 => (-10000) | 10 => 1 | 11 => 1 | 12 => 5000 | _ => 0)
    | 7 => (fun k => match k.val with | 0 => (-322) | 1 => (-740) | 2 => (-654) | 3 => (-10000) | 10 => 1 | 11 => 10000 | _ => 0)
    | 8 => (fun k => match k.val with | 0 => (-322) | 1 => (-740) | 2 => (-10000) | 10 => 10000 | _ => 0)
    | 9 => (fun k => match k.val with | 0 => 10000 | _ => 0)
    | 10 => (fun k => match k.val with | 0 => 322 | 1 => 740 | 2 => 10000 | _ => 0)
    | 11 => (fun k => match k.val with | 0 => 322 | 1 => 740 | 2 => 654 | 3 => 614 | 4 => 10000 | _ => 0)
    | 12 => (fun k => match k.val with | 0 => 322 | 1 => 740 | 2 => 654 | 3 => 10000 | _ => 0)
    | 13 => (fun k => match k.val with | 0 => 553 | 1 => (-26) | 2 => (-3678) | 3 => 572 | 4 => (-4499) | 5 => 282 | 6 => (-10000) | 10 => (-4938) | 11 => (-12) | 12 => (-21) | 13 => 10000 | _ => 0)
    | 14 => (fun k => match k.val with | 0 => 553 | 1 => (-26) | 2 => 329 | 3 => (-4710) | 4 => (-3439) | 5 => 282 | 6 => 1435 | 7 => (-10000) | 10 => (-13) | 11 => (-42) | 12 => (-2469) | 13 => (-33) | 14 => (-33) | 15 => 1 | _ => 0)
    | _ => (fun k => match k.val with | 0 => 553 | 1 => (-26) | 2 => (-4668) | 3 => (-3387) | 4 => 848 | 5 => 282 | 6 => 1435 | 7 => 1675 | 8 => (-2000) | 10 => (-42) | 11 => (-4938) | 12 => (-6) | 13 => (-33) | 14 => 10000 | _ => 0)
  A    := fun g i j => sparseSymAt (entries_4 g) i.val j.val

set_option maxRecDepth 500000 in
set_option maxHeartbeats 8000000 in
theorem block_4_D_nonneg : ∀ k : Fin 16, 0 ≤ block_4.D k := by
  have h : allFin 16 (fun k => decide (0 ≤ block_4.D k)) = true := by decide
  intro k
  exact of_decide_eq_true ((allFin_true_iff.mp h) k)

def Qlo_4 : Fin 16 → Fin 16 → Int :=
  fun i => match i.val with
    | 0 => (fun j => match j.val with | 0 => 143965555269876 | _ => 0)
    | 1 => (fun j => match j.val with | 0 => (-72567530358738) | 1 => 130003731147490 | _ => 0)
    | 2 => (fun j => match j.val with | 0 => (-34465639257552) | 1 => (-24110317347034) | 2 => 142609976134122 | _ => 0)
    | 3 => (fun j => match j.val with | 0 => 513803964198 | 1 => 6689291528570 | 2 => (-6490908861332) | 3 => 128333538207243 | _ => 0)
    | 4 => (fun j => match j.val with | 0 => 513803964198 | 1 => 6687113795296 | 2 => (-6491705748708) | 3 => 4998166687417 | 4 => 128341821352110 | _ => 0)
    | 5 => (fun j => match j.val with | 0 => 513803964198 | 1 => 6688596262669 | 2 => (-6490094305306) | 3 => 5002273821036 | 4 => 4997878962694 | 5 => 128338327098417 | _ => 0)
    | 6 => (fun j => match j.val with | 0 => (-21436328028948) | 1 => (-11113967922310) | 2 => 12213723913020 | 3 => 4917134532744 | 4 => (-61423735793606) | 5 => (-48272863183038) | 6 => 136293298288498 | _ => 0)
    | 7 => (fun j => match j.val with | 0 => (-21436328028948) | 1 => (-11115240365650) | 2 => 12211998894740 | 3 => (-48272609649686) | 4 => 4919558633474 | 5 => (-61422412824938) | 6 => 12222211660949 | 7 => 136293360470949 | _ => 0)
    | 8 => (fun j => match j.val with | 0 => (-21436328028948) | 1 => (-11114884516926) | 2 => 12214996558576 | 3 => (-61418061367574) | 4 => (-48275355967574) | 5 => 4919412252426 | 6 => 12220298736004 | 7 => 12220298736004 | 8 => 136293647806004 | _ => 0)
    | 9 => (fun j => match j.val with | 0 => 4241690340000 | 1 => (-28166312170000) | 2 => (-71736657680000) | 3 => (-20575918930000) | 4 => (-20575918930000) | 5 => (-20575918930000) | 6 => (-11980914820000) | 7 => (-11980914820000) | 8 => (-11980914820000) | 9 => 372078100000000 | _ => 0)
    | 10 => (fun j => match j.val with | 0 => 21436328028948 | 1 => 11114884516926 | 2 => (-12214996558576) | 3 => 61418061367574 | 4 => 48275355967574 | 5 => (-4919412252426) | 6 => (-12220298646004) | 7 => (-12220298646004) | 8 => (-136292747806004) | 9 => 11980914820000 | 10 => 136292747806004 | _ => 0)
    | 11 => (fun j => match j.val with | 0 => 21436328028948 | 1 => 11113967922310 | 2 => (-12213723913020) | 3 => (-4917134532744) | 4 => 61423735793606 | 5 => 48272863183038 | 6 => (-136292398288480) | 7 => (-12222211570940) | 8 => (-12220298646004) | 9 => 11980914820000 | 10 => 12220298646004 | 11 => 136292398288480 | _ => 0)
    | 12 => (fun j => match j.val with | 0 => 21436328028948 | 1 => 11115240365650 | 2 => (-12211998894740) | 3 => 48272609649686 | 4 => (-4919558633474) | 5 => 61422412824938 | 6 => (-12222211570940) | 7 => (-136292460470940) | 8 => (-12220298646004) | 9 => 11980914820000 | 10 => 12220298646004 | 11 => 12222211570940 | 12 => 136292460470940 | _ => 0)
    | 13 => (fun j => match j.val with | 0 => (-513803964198) | 1 => (-6687113795296) | 2 => 6491705748708 | 3 => (-4998166687417) | 4 => (-128341821352110) | 5 => (-4997878962694) | 6 => 61423731969056 | 7 => (-4919559757916) | 8 => 48274911547574 | 9 => 20575918930000 | 10 => (-48275355967574) | 11 => (-61423735793606) | 12 => 4919558633474 | 13 => 128342740823878 | _ => 0)
    | 14 => (fun j => match j.val with | 0 => (-513803964198) | 1 => (-6688596262669) | 2 => 6490094305306 | 3 => (-5002273821036) | 4 => (-4997878962694) | 5 => (-128338327098417) | 6 => 48272418762543 | 7 => 61422409044821 | 8 => (-4919413422426) | 9 => 20575918930000 | 10 => 4919412252426 | 11 => (-48272863183038) | 12 => (-61422412824938) | 13 => 4997879101540 | 14 => 128339246585656 | _ => 0)
    | _ => (fun j => match j.val with | 0 => (-513803964198) | 1 => (-6689291528570) | 2 => 6490908861332 | 3 => (-128333538207243) | 4 => (-4998166687417) | 5 => (-5002273821036) | 6 => (-4917135657564) | 7 => 48272165229308 | 8 => 61418057587574 | 9 => 20575918930000 | 10 => (-61418061367574) | 11 => 4917134532744 | 12 => (-48272609649686) | 13 => 4998166781821 | 14 => 5002273923441 | _ => 128334457686634)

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
  rank := 7
  D    := fun k => match k.val with | 0 => 2242345 | 1 => 1148184 | 2 => 1059387 | 3 => 623987 | 4 => 2336176 | 5 => 15166560000 | _ => 21923700000000
  L    := fun i => match i.val with
    | 0 => (fun k => match k.val with | 0 => (-7155) | 1 => (-360) | 2 => 1855 | 3 => (-1845) | 4 => 5000 | _ => 0)
    | 1 => (fun k => match k.val with | 0 => 1719 | 1 => (-2635) | 2 => (-10000) | _ => 0)
    | 2 => (fun k => match k.val with | 0 => (-1719) | 1 => 2635 | 2 => 10000 | _ => 0)
    | 3 => (fun k => match k.val with | 0 => 10000 | _ => 0)
    | 4 => (fun k => match k.val with | 0 => 53 | 1 => (-979) | 2 => (-178) | 3 => (-1146) | 4 => (-553) | 5 => 11 | _ => 1)
    | 5 => (fun k => match k.val with | 0 => (-768) | 1 => 2323 | 2 => 2665 | 3 => (-688) | 4 => (-498) | 5 => (-50) | _ => 0)
    | 6 => (fun k => match k.val with | 0 => (-2826) | 1 => (-6517) | 2 => 744 | 3 => 10000 | _ => 0)
    | 7 => (fun k => match k.val with | 0 => 1080 | 1 => 10000 | _ => 0)
    | 8 => (fun k => match k.val with | 0 => 768 | 1 => (-2323) | 2 => (-2665) | 3 => 688 | 4 => 498 | 5 => 50 | _ => 0)
    | _ => fun _ => (0 : Int)
  A    := fun g i j => sparseSymAt (entries_5 g) i.val j.val

set_option maxRecDepth 500000 in
set_option maxHeartbeats 8000000 in
theorem block_5_D_nonneg : ∀ k : Fin 7, 0 ≤ block_5.D k := by
  have h : allFin 7 (fun k => decide (0 ≤ block_5.D k)) = true := by decide
  intro k
  exact of_decide_eq_true ((allFin_true_iff.mp h) k)

def Qlo_5 : Fin 10 → Fin 10 → Int :=
  fun i => match i.val with
    | 0 => (fun j => match j.val with | 0 => 179117315134375 | _ => 0)
    | 1 => (fun j => match j.val with | 0 => (-46142060506125) | 1 => 120536841876945 | _ => 0)
    | 2 => (fun j => match j.val with | 0 => 46142060506125 | 1 => (-120536841876945) | 2 => 120536841876945 | _ => 0)
    | 3 => (fun j => match j.val with | 0 => (-160439784750000) | 1 => 38545910550000 | 2 => (-38545910550000) | 3 => 224234500000000 | _ => 0)
    | 4 => (fun j => match j.val with | 0 => (-5935651130555) | 1 => 5051932264275 | 2 => (-5051932264275) | 3 => 1188442850000 | 4 => 26433100503233 | _ => 0)
    | 5 => (fun j => match j.val with | 0 => 11573717140125 | 1 => (-38221144303560) | 2 => 38221144303560 | 3 => (-17221209600000) | 4 => (-10411291238478) | 5 => 53833713845123 | _ => 0)
    | 6 => (fun j => match j.val with | 0 => 37983581652870 | 1 => 942040760850 | 2 => (-942040760850) | 3 => (-63368669700000) | 4 => (-301463598282) | 5 => (-14708153801264) | 6 => 129657949388828 | _ => 0)
    | 7 => (fun j => match j.val with | 0 => (-21460959153000) | 1 => (-26091690060600) | 2 => 26091690060600 | 3 => 24217326000000 | 4 => (-11112369532200) | 5 => 24812423683200 | 6 => (-81670967607600) | 7 => 117433871208000 | _ => 0)
    | 8 => (fun j => match j.val with | 0 => (-11573717140125) | 1 => 38221144303560 | 2 => (-38221144303560) | 3 => 17221209600000 | 4 => 10411291238478 | 5 => (-53833713845123) | 6 => 14708153801264 | 7 => (-24812423683200) | 8 => 53833713845123 | _ => 0)
    | _ => fun _ => (0 : Int)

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
  D    := fun k => match k.val with | 0 => 1570938 | 1 => 1083819 | 2 => 860539 | 3 => 596265 | 4 => 34832400000000 | _ => 100000000
  L    := fun i => match i.val with
    | 0 => (fun k => match k.val with | 0 => (-1604) | 1 => 465 | 2 => (-1700) | 3 => 10000 | _ => 0)
    | 1 => (fun k => match k.val with | 0 => 1987 | 1 => 226 | 2 => (-3467) | 3 => 393 | 4 => 1 | _ => 1)
    | 2 => (fun k => match k.val with | 0 => 3106 | 1 => 10000 | _ => 0)
    | 3 => (fun k => match k.val with | 0 => 10000 | _ => 0)
    | 4 => (fun k => match k.val with | 0 => 1987 | 1 => 226 | 2 => (-3467) | 3 => 393 | 4 => 1 | _ => 0)
    | _ => (fun k => match k.val with | 0 => (-442) | 1 => (-1783) | 2 => 10000 | _ => 0)
  A    := fun g i j => sparseSymAt (entries_6 g) i.val j.val

set_option maxRecDepth 500000 in
set_option maxHeartbeats 8000000 in
theorem block_6_D_nonneg : ∀ k : Fin 6, 0 ≤ block_6.D k := by
  have h : allFin 6 (fun k => decide (0 ≤ block_6.D k)) = true := by decide
  intro k
  exact of_decide_eq_true ((allFin_true_iff.mp h) k)

def Qlo_6 : Fin 6 → Fin 6 → Int :=
  fun i => match i.val with
    | 0 => (fun j => match j.val with | 0 => 66389540894683 | _ => 0)
    | 1 => (fun j => match j.val with | 0 => 2522338895986 | 1 => 51526033752722 | _ => 0)
    | 2 => (fun j => match j.val with | 0 => (-2786692468512) | 1 => 12144666461436 | 2 => 123537109627368 | _ => 0)
    | 3 => (fun j => match j.val with | 0 => (-25197845520000) | 1 => 31214538060000 | 2 => 48793334280000 | 3 => 157093800000000 | _ => 0)
    | 4 => (fun j => match j.val with | 0 => 2522338895986 | 1 => 51525933752722 | 2 => 12144666461436 | 3 => 31214538060000 | 4 => 51525933752722 | _ => 0)
    | _ => (fun j => match j.val with | 0 => (-14414007141821) | 1 => (-31651303248854) | 2 => (-21481158145176) | 3 => (-6943545960000) | 4 => (-31651303248854) | _ => 89806361792323)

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
  fastTotalTrace x ≤ 12502657048127 * 72 - certObj x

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

theorem tourn5_r5_1over16_slack (g : Fin 34) :
    sumMatBlockTrace certBlocks g ≤ 12502657048127 * 72 - certObj g := by
  rw [sumMatBlockTrace_eq g]
  have hgLt := g.isLt
  by_cases h0 : g.val < 17
  · exact checkRange_sound slackOk 0 17 (by omega) slack_chk_0 g (by omega) h0
  exact checkRange_sound slackOk 17 17 (by omega) slack_chk_17 g (by omega) (by omega)

theorem tourn5_r5_1over16_bound {α : Type u} [OrderedCommRing α]
    (p : Fin 34 → α)
    (hp : ∀ g : Fin 34, OrderedCommRing.le OrderedCommRing.zero (p g))
    (hgram : ∀ b ∈ certBlocks, IsGramPSD b p) :
    OrderedCommRing.le
      (sumRing (fun g => OrderedCommRing.mul (p g) (rIntCast (certObj g))))
      (OrderedCommRing.mul (rIntCast (12502657048127 * 72)) (sumRing p)) :=
  sdp_gram_upper_bound 12502657048127 72 certObj certBlocks certBlocks_D_nonneg tourn5_r5_1over16_slack p hp hgram

end GodelAscension.FlagSDP_R2_Tourn5_R5_OneSixteenth_N6
