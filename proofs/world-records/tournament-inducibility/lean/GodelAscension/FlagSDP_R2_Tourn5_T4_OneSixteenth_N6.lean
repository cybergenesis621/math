/-
  AUTONOMOUSLY COMPILED BY GODEL-ASCENSION ROUND 2 (0-LLM, O(nnz) Sparse CoreKernel Compiler)
  Certificate kind: ldlt_gram (precomputed-Q + O(nnz) sparseSymDot + chunked decide) | G=34, B=7500553901293, denom=120, blocks=7
  Target rational bound: 7500553901293/120000000000000
  Theory: t5_4_n6_rq
  Kernel guarantee: ZERO Mathlib, ZERO sorry, ZERO native_decide!
-/
import GodelAscension.CoreKernel

namespace GodelAscension.FlagSDP_R2_Tourn5_T4_OneSixteenth_N6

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
  fun g => match g.val with | 4 => 2400000000000000 | 5 => 2400000000000000 | 12 => 4800000000000000 | 13 => 2400000000000000 | 14 => 4800000000000000 | 19 => 2400000000000000 | 26 => 2400000000000000 | _ => 0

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
  rank := 9
  D    := fun k => match k.val with | 0 => 652296 | 1 => 473424 | 2 => 774576 | 3 => 145032 | 4 => 50440 | 5 => 301000000000 | 6 => 4 | 7 => 4 | _ => 100
  L    := fun i => match i.val with
    | 0 => (fun k => match k.val with | 0 => (-1466) | 1 => (-3264) | 2 => 5000 | _ => 0)
    | 1 => (fun k => match k.val with | 0 => (-2317) | 1 => 5056 | 2 => (-28) | 3 => (-2229) | 4 => 10000 | _ => 0)
    | 2 => (fun k => match k.val with | 0 => (-2931) | 1 => 10000 | _ => 0)
    | 3 => (fun k => match k.val with | 0 => (-3349) | 1 => 3617 | 2 => (-128) | 3 => (-8482) | 4 => (-989) | 5 => 2 | _ => 0)
    | 4 => (fun k => match k.val with | 0 => 2624 | 1 => (-7528) | 2 => 14 | 3 => 1114 | 4 => (-5000) | 6 => 135 | 7 => (-2877) | 8 => 727 | _ => 0)
    | 5 => (fun k => match k.val with | 0 => (-1559) | 1 => 4759 | 2 => (-2445) | 3 => (-5759) | 4 => 494 | 5 => (-1) | 6 => (-3435) | 7 => (-4381) | _ => 2000)
    | 6 => (fun k => match k.val with | 0 => 1866 | 1 => (-7231) | 2 => 2431 | 3 => 4644 | 4 => 4506 | 5 => 1 | 6 => 3366 | 7 => 10000 | _ => 0)
    | 7 => (fun k => match k.val with | 0 => (-1866) | 1 => 7231 | 2 => (-2431) | 3 => (-4645) | 4 => (-4506) | 5 => (-1) | 6 => 10000 | _ => 0)
    | 8 => (fun k => match k.val with | 0 => (-6034) | 1 => (-4936) | 2 => 9 | 3 => 10000 | _ => 0)
    | _ => (fun k => match k.val with | 0 => 10000 | _ => 0)
  A    := fun g i j => sparseSymAt (entries_0 g) i.val j.val

set_option maxRecDepth 500000 in
set_option maxHeartbeats 8000000 in
theorem block_0_D_nonneg : ∀ k : Fin 9, 0 ≤ block_0.D k := by
  have h : allFin 9 (fun k => decide (0 ≤ block_0.D k)) = true := by decide
  intro k
  exact of_decide_eq_true ((allFin_true_iff.mp h) k)

def Qlo_0 : Fin 10 → Fin 10 → Int :=
  fun i => match i.val with
    | 0 => (fun j => match j.val with | 0 => 25810001237280 | _ => 0)
    | 1 => (fun j => match j.val with | 0 => (-5705586478704) | 1 => 21369236201104 | _ => 0)
    | 2 => (fun j => match j.val with | 0 => (-12649743901584) | 1 => 28366142417592 | 2 => 52946119037256 | _ => 0)
    | 3 => (fun j => match j.val with | 0 => (-2882384740848) | 1 => 15965297879896 | 2 => 23526630780024 | 3 => 25209937361024 | _ => 0)
    | 4 => (fun j => match j.val with | 0 => 9177665190144 | 1 => (-24867527671184) | 2 => (-40656130727424) | 3 => (-19745349249248) | 4 => 32761834450796 | _ => 0)
    | 5 => (fun j => match j.val with | 0 => (-15332246005200) | 1 => 15911468483696 | 2 => 25510868418984 | 3 => 18255155211144 | 4 => (-20710556870048) | 5 => 22061949031096 | _ => 0)
    | 6 => (fun j => match j.val with | 0 => 18804324716640 | 1 => (-19409759953776) | 2 => (-37800856728816) | 3 => (-22035206580496) | 4 => 28604858314632 | 5 => (-26860928898392) | 6 => 36056364352592 | _ => 0)
    | 7 => (fun j => match j.val with | 0 => (-18804324716640) | 1 => 19410083230104 | 2 => 37800856728816 | 3 => 22036436741920 | 4 => (-28605127742640) | 5 => 26861405248840 | 6 => (-36056457921376) | 7 => 36057666235016 | _ => 0)
    | 8 => (fun j => match j.val with | 0 => 13432347877920 | 1 => (-5928319195248) | 2 => (-11831927278416) | 3 => (-7573277456304) | 4 => 8879398076832 | 5 => (-13354215530880) | 6 => 16305294412464 | 7 => (-16306744732464) | 8 => 49787357347536 | _ => 0)
    | _ => (fun j => match j.val with | 0 => (-9562659360000) | 1 => (-15113698320000) | 2 => (-19118795760000) | 3 => (-21845393040000) | 4 => 17116247040000 | 5 => (-10169294640000) | 6 => 12171843360000 | 7 => (-12171843360000) | 8 => (-39359540640000) | _ => 65229600000000)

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
  D    := fun k => match k.val with | 0 => 971416 | 1 => 747164 | 2 => 339024 | 3 => 440144 | 4 => 235456 | _ => 1132000000000
  L    := fun i => match i.val with
    | 0 => (fun k => match k.val with | 0 => 75 | 1 => (-32) | 2 => (-367) | 3 => (-717) | 4 => 817 | _ => 1)
    | 1 => (fun k => match k.val with | 0 => (-2903) | 1 => (-498) | 2 => (-2784) | 3 => 5000 | _ => 0)
    | 2 => (fun k => match k.val with | 0 => 2876 | 1 => 1357 | 2 => 10000 | _ => 0)
    | 3 => (fun k => match k.val with | 0 => 4009 | 1 => 10000 | _ => 0)
    | 4 => (fun k => match k.val with | 0 => 10000 | _ => 0)
    | _ => (fun k => match k.val with | 0 => 4314 | 1 => (-8048) | 2 => (-1976) | 3 => 3157 | 4 => 5000 | _ => 0)
  A    := fun g i j => sparseSymAt (entries_1 g) i.val j.val

set_option maxRecDepth 500000 in
set_option maxHeartbeats 8000000 in
theorem block_1_D_nonneg : ∀ k : Fin 6, 0 ≤ block_1.D k := by
  have h : allFin 6 (fun k => decide (0 ≤ block_1.D k)) = true := by decide
  intro k
  exact of_decide_eq_true ((allFin_true_iff.mp h) k)

def Qlo_1 : Fin 6 → Fin 6 → Int :=
  fun i => match i.val with
    | 0 => (fun j => match j.val with | 0 => 1567329593272 | _ => 0)
    | 1 => (fun j => match j.val with | 0 => (-1431120669624) | 1 => 22003078001544 | _ => 0)
    | 2 => (fun j => match j.val with | 0 => (-1067128498336) | 1 => (-18053730514552) | 2 => 43313211389052 | _ => 0)
    | 3 => (fun j => match j.val with | 0 => 52988025800 | 1 => (-15026339497832) | 2 => 21339329275744 | 3 => 90329076636696 | _ => 0)
    | 4 => (fun j => match j.val with | 0 => 728562000000 | 1 => (-28200206480000) | 2 => 27937924160000 | 3 => 38944067440000 | 4 => 97141600000000 | _ => 0)
    | _ => (fun j => match j.val with | 0 => 718122213376 | 1 => (-358301046800) | 2 => (-2806573415680) | 3 => (-43331288026384) | 4 => 41906886240000 | _ => 78069575873072)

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
  D    := fun k => match k.val with | 0 => 947930 | 1 => 213861 | 2 => 952150000000 | 3 => 1 | 4 => 1 | 5 => 1 | 6 => 1 | 7 => 1 | 8 => 1 | _ => 100000000
  L    := fun i => match i.val with
    | 0 => (fun k => match k.val with | 0 => 589 | 1 => (-2422) | 2 => (-2) | 3 => (-55) | 4 => (-1442) | 5 => 1256 | 6 => 10000 | _ => 0)
    | 1 => (fun k => match k.val with | 0 => (-2899) | 1 => 10000 | _ => 0)
    | 2 => (fun k => match k.val with | 0 => 10000 | _ => 0)
    | 3 => (fun k => match k.val with | 0 => (-589) | 1 => 2422 | 2 => 2 | _ => 0)
    | 4 => (fun k => match k.val with | 3 => 38 | 4 => 451 | 5 => (-290) | 6 => (-2478) | 7 => (-3571) | 8 => (-7131) | 9 => 1 | _ => 0)
    | 5 => (fun k => match k.val with | 0 => (-1155) | 1 => 3789 | 2 => (-1) | 3 => 5678 | 4 => (-8977) | 5 => (-781) | 6 => (-4995) | 7 => 10000 | _ => 0)
    | 6 => (fun k => match k.val with | 0 => 1744 | 1 => (-6211) | 2 => (-1) | 3 => (-5700) | 4 => 10000 | _ => 0)
    | 7 => (fun k => match k.val with | 3 => 6751 | 4 => 2917 | 5 => 10000 | _ => 0)
    | 8 => (fun k => match k.val with | 0 => (-1744) | 1 => 6211 | 2 => 1 | 3 => 10000 | _ => 0)
    | _ => (fun k => match k.val with | 0 => 1155 | 1 => (-3789) | 2 => 1 | 3 => (-7179) | 4 => 6524 | 5 => (-959) | 6 => 4299 | 7 => (-5693) | 8 => 10000 | _ => 0)
  A    := fun g i j => sparseSymAt (entries_2 g) i.val j.val

set_option maxRecDepth 500000 in
set_option maxHeartbeats 8000000 in
theorem block_2_D_nonneg : ∀ k : Fin 10, 0 ≤ block_2.D k := by
  have h : allFin 10 (fun k => decide (0 ≤ block_2.D k)) = true := by decide
  intro k
  exact of_decide_eq_true ((allFin_true_iff.mp h) k)

def Qlo_2 : Fin 10 → Fin 10 → Int :=
  fun i => match i.val with
    | 0 => (fun j => match j.val with | 0 => 5392087073779 | _ => 0)
    | 1 => (fun j => match j.val with | 0 => (-6798314322230) | 1 => 29352694253930 | _ => 0)
    | 2 => (fun j => match j.val with | 0 => 5583307700000 | 1 => (-27480490700000) | 2 => 94793000000000 | _ => 0)
    | 3 => (fun j => match j.val with | 0 => (-5391983413854) | 1 => 6798314322230 | 2 => (-5583307700000) | 3 => 5391983413854 | _ => 0)
    | 4 => (fun j => match j.val with | 0 => (-25796672) | 4 => 170032631 | _ => 0)
    | 5 => (fun j => match j.val with | 0 => (-703203752580) | 1 => 11277189965850 | 2 => (-10948591500000) | 3 => 703165454188 | 4 => (-26938763) | 5 => 5287250642030 | _ => 0)
    | 6 => (fun j => match j.val with | 0 => 6095134761542 | 1 => (-18075504288080) | 2 => 16531899200000 | 3 => (-6095148868042) | 4 => 4293400 | 5 => (-5990299844619) | 6 => 12085459068061 | _ => 0)
    | 7 => (fun j => match j.val with | 0 => 7982381 | 4 => (-1327895) | 5 => 4336269 | 6 => (-9310700) | 7 => 154084890 | _ => 0)
    | 8 => (fun j => match j.val with | 0 => (-6095149418042) | 1 => 18075504288080 | 2 => (-16531899200000) | 3 => 6095148868042 | 4 => 380000 | 5 => 5990234490019 | 6 => (-12085383578061) | 7 => 67510000 | 8 => 12085426578061 | _ => 0)
    | _ => (fun j => match j.val with | 0 => 703198226921 | 1 => (-11277189965850) | 2 => 10948591500000 | 3 => (-703165454188) | 4 => (-58685587) | 5 => (-5287189238667) | 6 => 5990283870319 | 7 => (-39024921) | 8 => (-5990249500019) | _ => 5287258167779)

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
  D    := fun k => match k.val with | 0 => 946950400 | 1 => 824725000000 | 2 => 4 | 3 => 1 | 4 => 1 | _ => 100000000
  L    := fun i => match i.val with
    | 0 => (fun k => match k.val with | 0 => (-1) | 1 => 2 | _ => 0)
    | 1 => (fun k => match k.val with | 0 => 62 | 1 => 1 | 2 => 3014 | 3 => (-2403) | 4 => 10000 | _ => 0)
    | 2 => (fun k => match k.val with | 0 => 63 | 1 => (-1) | 2 => 5000 | _ => 0)
    | 3 => (fun k => match k.val with | 0 => 125 | _ => 0)
    | 4 => (fun k => match k.val with | 0 => 63 | 1 => (-1) | 2 => (-2861) | 3 => 10000 | _ => 0)
    | _ => (fun k => match k.val with | 0 => 62 | 1 => 1 | 2 => 1221 | 3 => 361 | 4 => 4989 | _ => 1)
  A    := fun g i j => sparseSymAt (entries_3 g) i.val j.val

set_option maxRecDepth 500000 in
set_option maxHeartbeats 8000000 in
theorem block_3_D_nonneg : ∀ k : Fin 6, 0 ≤ block_3.D k := by
  have h : allFin 6 (fun k => decide (0 ≤ block_3.D k)) = true := by decide
  intro k
  exact of_decide_eq_true ((allFin_true_iff.mp h) k)

def Qlo_3 : Fin 6 → Fin 6 → Int :=
  fun i => match i.val with
    | 0 => (fun j => match j.val with | 0 => 3299846950400 | _ => 0)
    | 1 => (fun j => match j.val with | 0 => 1590739075200 | 1 => 4464944448793 | _ => 0)
    | 2 => (fun j => match j.val with | 0 => (-1709107875200) | 1 => 2874123542400 | 2 => 4583271137600 | _ => 0)
    | 3 => (fun j => match j.val with | 0 => (-118368800000) | 1 => 7338865600000 | 2 => 7457234400000 | 3 => 14796100000000 | _ => 0)
    | 4 => (fun j => match j.val with | 0 => (-1709107875200) | 1 => 2874004740184 | 2 => 4583113917600 | 3 => 7457234400000 | 4 => 4583303878884 | _ => 0)
    | _ => (fun j => match j.val with | 0 => 1590739075200 | 1 => 4464866080493 | 2 => 2874087682400 | 3 => 7338865600000 | 4 => 2874052899276 | _ => 4464933321406)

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
  D    := fun k => match k.val with | 0 => 1924451 | 1 => 1901989 | 2 => 1874089 | 3 => 1383607 | 4 => 1382179 | 5 => 1306153 | 6 => 1114590 | 7 => 1041990 | 8 => 948991 | 9 => 2477748 | 10 => 559136 | 11 => 1776596 | 12 => 19161000000000 | 13 => 1 | 14 => 25 | _ => 100000000
  L    := fun i => match i.val with
    | 0 => (fun k => match k.val with | 0 => (-1252) | 1 => (-1403) | 2 => (-1596) | 3 => 209 | 4 => 371 | 5 => 428 | 6 => 433 | 7 => 867 | 8 => 898 | 9 => (-587) | 10 => (-1706) | 11 => (-1561) | 12 => 1 | _ => 0)
    | 1 => (fun k => match k.val with | 0 => (-544) | 1 => (-610) | 2 => (-694) | 3 => (-15) | 4 => (-330) | 5 => (-411) | 6 => (-134) | 7 => (-646) | 8 => (-381) | 9 => 40 | 10 => 116 | 11 => 106 | 12 => 1 | 13 => 10000 | _ => 0)
    | 2 => (fun k => match k.val with | 0 => 1252 | 1 => 1403 | 2 => 1596 | 3 => (-209) | 4 => (-371) | 5 => (-428) | 6 => (-433) | 7 => (-867) | 8 => (-898) | 9 => 587 | 10 => 1706 | 11 => 1561 | 12 => (-1) | 13 => (-3037) | 14 => 2000 | _ => 0)
    | 3 => (fun k => match k.val with | 0 => (-3166) | 1 => (-6225) | 2 => 2229 | 3 => 1234 | 4 => (-2414) | 5 => 454 | 6 => (-1654) | 7 => (-1133) | 8 => (-1382) | 9 => (-1560) | 10 => 10000 | _ => 0)
    | 4 => (fun k => match k.val with | 0 => 3258 | 1 => (-2847) | 2 => (-5956) | 3 => (-2122) | 4 => (-746) | 5 => (-2395) | 6 => (-1222) | 7 => (-659) | 8 => (-123) | 9 => 5000 | _ => 0)
    | 5 => (fun k => match k.val with | 0 => (-5811) | 1 => 2661 | 2 => (-3568) | 3 => 215 | 4 => 1058 | 5 => (-575) | 6 => 1174 | 7 => (-2750) | 8 => (-2334) | 9 => (-1560) | 10 => (-4535) | 11 => 5000 | _ => 0)
    | 6 => (fun k => match k.val with | 0 => (-1080) | 1 => (-1211) | 2 => 10000 | _ => 0)
    | 7 => (fun k => match k.val with | 0 => 10000 | _ => 0)
    | 8 => (fun k => match k.val with | 0 => (-1080) | 1 => 10000 | _ => 0)
    | 9 => (fun k => match k.val with | 0 => 544 | 1 => 610 | 2 => 694 | 3 => 15 | 4 => 330 | 5 => 411 | 6 => 134 | 7 => 646 | 8 => 381 | 9 => (-40) | 10 => (-116) | 11 => (-106) | 12 => (-1) | 13 => (-5143) | 14 => (-83) | _ => 1)
    | 10 => (fun k => match k.val with | 0 => (-3079) | 1 => (-2735) | 2 => (-126) | 3 => 10000 | _ => 0)
    | 11 => (fun k => match k.val with | 0 => 537 | 1 => (-3057) | 2 => (-2750) | 3 => (-2413) | 4 => (-3972) | 5 => (-595) | 6 => (-3265) | 7 => (-1095) | 8 => 10000 | _ => 0)
    | 12 => (fun k => match k.val with | 0 => (-2370) | 1 => 284 | 2 => (-3390) | 3 => (-2413) | 4 => 1417 | 5 => (-3507) | 6 => 10000 | _ => 0)
    | 13 => (fun k => match k.val with | 0 => (-1552) | 1 => 977 | 2 => 3451 | 3 => (-182) | 4 => 10000 | _ => 0)
    | 14 => (fun k => match k.val with | 0 => 3412 | 1 => (-1197) | 2 => 1395 | 3 => 1460 | 4 => (-1844) | 5 => 10000 | _ => 0)
    | _ => (fun k => match k.val with | 0 => 1133 | 1 => 3576 | 2 => (-1028) | 3 => (-3924) | 4 => (-1942) | 5 => (-1752) | 6 => (-1780) | 7 => 10000 | _ => 0)
  A    := fun g i j => sparseSymAt (entries_4 g) i.val j.val

set_option maxRecDepth 500000 in
set_option maxHeartbeats 8000000 in
theorem block_4_D_nonneg : ∀ k : Fin 16, 0 ≤ block_4.D k := by
  have h : allFin 16 (fun k => decide (0 ≤ block_4.D k)) = true := by decide
  intro k
  exact of_decide_eq_true ((allFin_true_iff.mp h) k)

def Qlo_4 : Fin 16 → Fin 16 → Int :=
  fun i => match i.val with
    | 0 => (fun j => match j.val with | 0 => 39752783959895 | _ => 0)
    | 1 => (fun j => match j.val with | 0 => 22336214136705 | 1 => 22336499566131 | _ => 0)
    | 2 => (fun j => match j.val with | 0 => (-39752783959895) | 1 => (-22336244506705) | 2 => 39752893183264 | _ => 0)
    | 3 => (fun j => match j.val with | 0 => 6675806842697 | 1 => 10472835351450 | 2 => (-6675806842697) | 3 => 180877765771688 | _ => 0)
    | 4 => (fun j => match j.val with | 0 => 6664831284793 | 1 => 10474936063402 | 2 => (-6664831284793) | 3 => (-29710997991463) | 4 => 180891446277535 | _ => 0)
    | 5 => (fun j => match j.val with | 0 => 6677226419732 | 1 => 10470952591386 | 2 => (-6677226419732) | 3 => (-29692990102367) | 4 => (-29705188256304) | 5 => 180883454135168 | _ => 0)
    | 6 => (fun j => match j.val with | 0 => (-24076752699203) | 1 => (-10470505914290) | 2 => 24076752699203 | 3 => 62691777152055 | 4 => (-111834671297527) | 5 => (-60918976372939) | 6 => 192442886456669 | _ => 0)
    | 7 => (fun j => match j.val with | 0 => (-24094126520000) | 1 => (-10469013440000) | 2 => 24094126520000 | 3 => (-60928118660000) | 4 => 62698613580000 | 5 => (-111829847610000) | 6 => (-20784070800000) | 7 => 192445100000000 | _ => 0)
    | 8 => (fun j => match j.val with | 0 => (-24082740005840) | 1 => (-10471479448480) | 2 => 24082740005840 | 3 => (-111818578434720) | 4 => (-60921077096640) | 5 => 62689550831880 | 6 => (-20788407143600) | 7 => (-20784070800000) | 8 => 192443579646400 | _ => 0)
    | 9 => (fun j => match j.val with | 0 => (-22336214136705) | 1 => (-22336450996131) | 2 => 22336225605996 | 3 => (-10472835351450) | 4 => (-10474936063402) | 5 => (-10470952591386) | 6 => 10470505914290 | 7 => 10469013440000 | 8 => 10471479448480 | 9 => 22336526188805 | _ => 0)
    | 10 => (fun j => match j.val with | 0 => 17985513687797 | 1 => 6352929374842 | 2 => (-17985513687797) | 3 => 67689208694283 | 4 => (-32448699388693) | 5 => 24407333458856 | 6 => 10337612496385 | 7 => (-59253846290000) | 8 => (-45619983750680) | 9 => (-6352929374842) | 10 => 170862017977180 | _ => 0)
    | 11 => (fun j => match j.val with | 0 => 17978864979348 | 1 => 6351543676292 | 2 => (-17978864979348) | 3 => 24411964725131 | 4 => 67689284858002 | 5 => (-32452248004354) | 6 => (-45612337470257) | 7 => 10334301870000 | 8 => (-59259908331960) | 9 => (-6351543676292) | 10 => (-20016666297118) | 11 => 170857460690224 | _ => 0)
    | 12 => (fun j => match j.val with | 0 => 17986591669118 | 1 => 6353617063516 | 2 => (-17986591669118) | 3 => (-32446526678400) | 4 => 24415971072497 | 5 => 67682645390940 | 6 => (-59259931985236) | 7 => (-45609488700000) | 8 => 10327473539600 | 9 => (-6353617063516) | 10 => (-20020127899670) | 11 => (-20018382628490) | 12 => 170854922828595 | _ => 0)
    | 13 => (fun j => match j.val with | 0 => (-4114552298965) | 1 => (-8554582861798) | 2 => 4114552298965 | 3 => (-21372047363978) | 4 => (-63318261814963) | 5 => 13794118219443 | 6 => 65650166598777 | 7 => (-29867479520000) | 8 => 21808120318160 | 9 => 8554582861798 | 10 => 780834283739 | 11 => (-79362623135133) | 12 => 5874682250644 | 13 => 167033944488642 | _ => 0)
    | 14 => (fun j => match j.val with | 0 => (-4132295137521) | 1 => (-8555120119388) | 2 => 4132295137521 | 3 => 13786409561072 | 4 => (-21364202326277) | 5 => (-63315237723293) | 6 => 21809077081803 | 7 => 65662268120000 | 8 => (-29858333286960) | 9 => 8555120119388 | 10 => 5880563300577 | 11 => 773960677287 | 12 => (-79363962839014) | 13 => (-29247997809200) | 14 => 167040646579214 | _ => 0)
    | _ => (fun j => match j.val with | 0 => (-4132577258334) | 1 => (-8555683732568) | 2 => 4132577258334 | 3 => (-63320152123130) | 4 => 13776152336002 | 5 => (-21372774091917) | 6 => (-29857101977744) | 7 => 21804029830000 | 8 => 65660291418360 | 9 => 8555683732568 | 10 => (-79365589600705) | 11 => 5868607077523 | 12 => 778109941916 | 13 => (-29241266503804) | 14 => (-29250322815840) | _ => 167029992730279)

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
  D    := fun k => match k.val with | 0 => 3063863 | 1 => 1633371 | 2 => 1447427 | 3 => 1018402 | 4 => 448231 | 5 => 541673600 | 6 => 1479225000000 | 7 => 1 | _ => 25
  L    := fun i => match i.val with
    | 0 => (fun k => match k.val with | 0 => (-732) | 1 => (-9680) | 2 => (-110) | 3 => 223 | 4 => (-416) | 5 => (-14) | 6 => 2 | _ => 0)
    | 1 => (fun k => match k.val with | 0 => 649 | 1 => 10000 | _ => 0)
    | 2 => (fun k => match k.val with | 0 => (-4388) | 1 => (-1351) | 2 => 10000 | _ => 0)
    | 3 => (fun k => match k.val with | 0 => 10000 | _ => 0)
    | 4 => (fun k => match k.val with | 7 => (-12) | 8 => 2000 | _ => 0)
    | 5 => (fun k => match k.val with | 0 => (-41) | 1 => 160 | 2 => (-55) | 3 => 111 | 4 => (-208) | 5 => (-7) | 6 => 1 | 7 => 10000 | _ => 0)
    | 6 => (fun k => match k.val with | 0 => (-1880) | 1 => (-2030) | 2 => (-2838) | 3 => (-7503) | 4 => (-347) | 5 => 250 | _ => 0)
    | 7 => (fun k => match k.val with | 0 => 363 | 1 => 767 | 2 => (-1615) | 3 => 10000 | _ => 0)
    | 8 => (fun k => match k.val with | 0 => 886 | 1 => 123 | 2 => 2141 | 3 => (-120) | 4 => 10000 | _ => 0)
    | _ => (fun k => match k.val with | 0 => (-845) | 1 => (-282) | 2 => (-2086) | 3 => 8 | 4 => (-9792) | 5 => 7 | 6 => (-1) | 7 => (-5029) | _ => (-47))
  A    := fun g i j => sparseSymAt (entries_5 g) i.val j.val

set_option maxRecDepth 500000 in
set_option maxHeartbeats 8000000 in
theorem block_5_D_nonneg : ∀ k : Fin 9, 0 ≤ block_5.D k := by
  have h : allFin 9 (fun k => decide (0 ≤ block_5.D k)) = true := by decide
  intro k
  exact of_decide_eq_true ((allFin_true_iff.mp h) k)

def Qlo_5 : Fin 10 → Fin 10 → Int :=
  fun i => match i.val with
    | 0 => (fun j => match j.val with | 0 => 160861269187806 | _ => 0)
    | 1 => (fun j => match j.val with | 0 => (-159565856067684) | 1 => 164627602159463 | _ => 0)
    | 2 => (fun j => match j.val with | 0 => 29609710537088 | 1 => (-30792148027756) | 2 => 206717215326043 | _ => 0)
    | 3 => (fun j => match j.val with | 0 => (-22427477160000) | 1 => 19884470870000 | 2 => (-134442308440000) | 3 => 306386300000000 | _ => 0)
    | 4 => (fun j => match j.val with | 4 => 100000144 | _ => 0)
    | 5 => (fun j => match j.val with | 0 => 646471634380 | 1 => 2531867269433 | 2 => (-597940860756) | 3 => (-1256183830000) | 4 => (-120000) | 5 => 1589150121404 | _ => 0)
    | 6 => (fun j => match j.val with | 0 => 33229503750714 | 1 => (-36895711823560) | 2 => (-11323255304650) | 3 => (-57600624400000) | 5 => (-1832163532540) | 6 => 120457326973385 | _ => 0)
    | 7 => (fun j => match j.val with | 0 => (-10413006546118) | 1 => 13249761862581 | 2 => (-29948728643879) | 3 => 11121822690000 | 5 => 1413841739366 | 6 => (-74410686217440) | 7 => 106980031642941 | _ => 0)
    | 8 => (fun j => match j.val with | 0 => (-6164608254106) | 1 => 3770810449082 | 2 => 18806401383033 | 3 => 27145826180000 | 5 => (-1195480507083) | 6 => (-14944480017576) | 7 => (-5087385105460) | 8 => 53902429582394 | _ => 0)
    | _ => (fun j => match j.val with | 0 => 5502098484800 | 1 => (-6286344008515) | 2 => (-18210667206498) | 3 => (-25889642350000) | 4 => (-2289652) | 5 => (-393471607583) | 6 => 16780968877192 | 7 => 3664612141651 | 8 => (-52706625962438) | _ => 53099603868249)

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
  D    := fun k => match k.val with | 0 => 2084011 | 1 => 4769972 | 2 => 855770 | 3 => 1872080 | 4 => 40550900000000 | _ => 8018500000000
  L    := fun i => match i.val with
    | 0 => (fun k => match k.val with | 0 => (-305) | 1 => 740 | 2 => 1047 | 3 => (-248) | 4 => 1 | _ => 0)
    | 1 => (fun k => match k.val with | 0 => 10000 | _ => 0)
    | 2 => (fun k => match k.val with | 0 => (-807) | 1 => 5000 | _ => 0)
    | 3 => (fun k => match k.val with | 0 => 1617 | 1 => (-443) | 2 => 10000 | _ => 0)
    | 4 => (fun k => match k.val with | 0 => (-104) | 1 => 938 | 2 => 3097 | 3 => 5000 | _ => 0)
    | _ => (fun k => match k.val with | 0 => 51 | 1 => (-959) | 2 => (-3163) | 3 => (-4523) | 5 => 1 | _ => 0)
  A    := fun g i j => sparseSymAt (entries_6 g) i.val j.val

set_option maxRecDepth 500000 in
set_option maxHeartbeats 8000000 in
theorem block_6_D_nonneg : ∀ k : Fin 6, 0 ≤ block_6.D k := by
  have h : allFin 6 (fun k => decide (0 ≤ block_6.D k)) = true := by decide
  intro k
  exact of_decide_eq_true ((allFin_true_iff.mp h) k)

def Qlo_6 : Fin 6 → Fin 6 → Int :=
  fun i => match i.val with
    | 0 => (fun j => match j.val with | 0 => 44410044974725 | _ => 0)
    | 1 => (fun j => match j.val with | 0 => (-6356233550000) | 1 => 208401100000000 | _ => 0)
    | 2 => (fun j => match j.val with | 0 => 18161844447485 | 1 => (-16817968770000) | 2 => 120606510079739 | _ => 0)
    | 3 => (fun j => match j.val with | 0 => 6368416713925 | 1 => 33698457870000 | 2 => (-13284953530109) | 3 => 91962142872607 | _ => 0)
    | 4 => (fun j => match j.val with | 0 => 3830543308990 | 1 => (-2167371440000) | 2 => 22546075555208 | 3 => 24170647393104 | 4 => 59229411987274 | _ => 0)
    | _ => (fun j => match j.val with | 0 => (-4151575630275) | 1 => 1062845610000 | 2 => (-22957787380727) | 3 => (-24869682370299) | 4 => (-55021894126638) | _ => 59270514034993)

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
  fastTotalTrace x ≤ 7500553901293 * 120 - certObj x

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

theorem tourn5_t4_1over16_slack (g : Fin 34) :
    sumMatBlockTrace certBlocks g ≤ 7500553901293 * 120 - certObj g := by
  rw [sumMatBlockTrace_eq g]
  have hgLt := g.isLt
  by_cases h0 : g.val < 17
  · exact checkRange_sound slackOk 0 17 (by omega) slack_chk_0 g (by omega) h0
  exact checkRange_sound slackOk 17 17 (by omega) slack_chk_17 g (by omega) (by omega)

theorem tourn5_t4_1over16_bound {α : Type u} [OrderedCommRing α]
    (p : Fin 34 → α)
    (hp : ∀ g : Fin 34, OrderedCommRing.le OrderedCommRing.zero (p g))
    (hgram : ∀ b ∈ certBlocks, IsGramPSD b p) :
    OrderedCommRing.le
      (sumRing (fun g => OrderedCommRing.mul (p g) (rIntCast (certObj g))))
      (OrderedCommRing.mul (rIntCast (7500553901293 * 120)) (sumRing p)) :=
  sdp_gram_upper_bound 7500553901293 120 certObj certBlocks certBlocks_D_nonneg tourn5_t4_1over16_slack p hp hgram

end GodelAscension.FlagSDP_R2_Tourn5_T4_OneSixteenth_N6
