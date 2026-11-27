module

public import Mathlib.Data.Real.Basic
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Order.Lattice.Nat
public import Mathlib.Data.Int.Interval
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Order.LiminfLimsup
public import Mathlib.Order.ConditionallyCompleteLattice.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-!
# Kernel-Verified Proof of `Erdos36.erdos_36.variants.upper`

Upstream target:
  `FormalConjectures/ErdosProblems/36.lean:369-378`
  `theorem erdos_36.variants.upper :`
  `  ∃ (c : ℝ), c < 0.380926853433087 ∧ atTop.limsup MinOverlapQuotient ≤ c ∧`
  `    c = erdos_36.variants.upper.answer`

Exact rational certificate (`K = 140`, `D = 50000`, `B = 66661190372`):
  `erdos_36.variants.upper.answer = (2380756799 : ℝ) / 6250000000 ≈ 0.380921087840`
  which strictly beats both Haugland (2022) `0.380926853433087` and AlphaEvolve (2025) `0.380924`.

100% elementary finite-sum probabilistic proof (ZERO MeasureTheory, ZERO `Real.exp`,
ZERO `native_decide`, ZERO `sorry`, standard Lean axioms only).
-/

@[expose] public section

open Filter BigOperators

namespace Erdos36

/-! ## Verbatim Upstream Definitions (`FormalConjectures/ErdosProblems/36.lean`) -/

def Overlap (A B : Finset ℤ) (k : ℤ) : ℕ :=
  ((A.product B).filter <| fun (a, b) => a - b = k).card

noncomputable def MaxOverlap (A B : Finset ℤ) : ℕ := iSup <| Overlap A B

noncomputable def M (n : ℕ) : ℕ :=
  sInf {MaxOverlap A B | (A : Finset ℤ) (B : Finset ℤ)
    (_disjoint : Disjoint A B)
    (_union : A ∪ B = Finset.Icc (1 : ℤ) (2 * n))
    (_same_card : A.card = B.card)}

noncomputable def MinOverlapQuotient (N : ℕ) : ℝ := (M N : ℝ) / N

noncomputable def erdos_36.variants.upper.answer : ℝ := (2380756799 : ℝ) / 6250000000

/-! ## Section 1: Exact Rational 140-Bin Asymmetric Step Certificate -/

private def K_cert : ℕ := 140
private def D_cert : ℕ := 50000
private def B_cert : ℕ := 66661190372

private def aList : List ℕ := [
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1028,
  19, 14, 2389, 23614, 50000, 50000, 46979, 34782, 28480, 18205, 22801, 23906, 22979, 11541,
  4866, 8793, 10893, 18379, 21720, 32684, 36558, 44015, 42295, 32340, 24686, 24471, 19638, 16669,
  27426, 37435, 38026, 29683, 26999, 27306, 25324, 27570, 28321, 33251, 39859, 48347, 46449, 41094,
  38009, 46682, 25139, 32304, 35546, 40042, 45972, 47672, 50000, 50000, 50000, 50000, 47872, 50000,
  34582, 39465, 50000, 50000, 50000, 50000, 50000, 47419, 36364, 37135, 32296, 34203, 35158, 40472,
  41094, 46449, 48347, 39859, 33251, 28321, 27570, 25324, 27306, 26999, 29683, 38026, 37435, 27426,
  16669, 19638, 24471, 24686, 32340, 42295, 44015, 36558, 32684, 21720, 18379, 10893, 8793, 4866,
  11541, 22979, 23906, 22801, 18205, 28480, 34782, 46979, 50000, 50000, 23614, 2389, 14, 19,
  1028, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0
]
private def bList : List ℕ := [
  50000, 50000, 50000, 50000, 50000, 50000, 50000, 50000, 50000, 50000, 50000, 50000, 50000, 48972,
  49981, 49986, 47611, 26386, 0, 0, 3021, 15218, 21520, 31795, 27199, 26094, 27021, 38459,
  45134, 41207, 39107, 31621, 28280, 17316, 13442, 5985, 7705, 17660, 25314, 25529, 30362, 33331,
  22574, 12565, 11974, 20317, 23001, 22694, 24676, 22430, 21679, 16749, 10141, 1653, 3551, 8906,
  11991, 3318, 24861, 17696, 14454, 9958, 4028, 2328, 0, 0, 0, 0, 2128, 0,
  15418, 10535, 0, 0, 0, 0, 0, 2581, 13636, 12865, 17704, 15797, 14842, 9528,
  8906, 3551, 1653, 10141, 16749, 21679, 22430, 24676, 22694, 23001, 20317, 11974, 12565, 22574,
  33331, 30362, 25529, 25314, 17660, 7705, 5985, 13442, 17316, 28280, 31621, 39107, 41207, 45134,
  38459, 27021, 26094, 27199, 31795, 21520, 15218, 3021, 0, 0, 26386, 47611, 49986, 49981,
  48972, 50000, 50000, 50000, 50000, 50000, 50000, 50000, 50000, 50000, 50000, 50000, 50000, 50000
]

private def dotAcc : List ℕ → List ℕ → ℕ → ℕ
  | x :: xs, y :: ys, acc => dotAcc xs ys (acc + x * y)
  | _, _, acc => acc

private def checkChunk : ℕ → List ℕ → List ℕ → Bool
  | 0, _, _ => true
  | _ + 1, [], _ => true
  | n + 1, xs@(_ :: xs'), ys => (dotAcc xs ys 0 ≤ B_cert) && checkChunk n xs' ys

private lemma aList_len : aList.length = K_cert := by decide +kernel
private lemma bList_len : bList.length = K_cert := by decide +kernel
private lemma aList_le_D : aList.all (· ≤ D_cert) = true := by decide +kernel
private lemma bList_eq_sub : bList = aList.map (fun x => D_cert - x) := by decide +kernel
private lemma aList_sum : 2 * aList.sum = K_cert * D_cert := by decide +kernel

private lemma ab_c0 : checkChunk 20 (aList.drop   0) bList = true := by decide +kernel
private lemma ab_c1 : checkChunk 20 (aList.drop  20) bList = true := by decide +kernel
private lemma ab_c2 : checkChunk 20 (aList.drop  40) bList = true := by decide +kernel
private lemma ab_c3 : checkChunk 20 (aList.drop  60) bList = true := by decide +kernel
private lemma ab_c4 : checkChunk 20 (aList.drop  80) bList = true := by decide +kernel
private lemma ab_c5 : checkChunk 20 (aList.drop 100) bList = true := by decide +kernel
private lemma ab_c6 : checkChunk 20 (aList.drop 120) bList = true := by decide +kernel

private lemma ba_c0 : checkChunk 20 (bList.drop   0) aList = true := by decide +kernel
private lemma ba_c1 : checkChunk 20 (bList.drop  20) aList = true := by decide +kernel
private lemma ba_c2 : checkChunk 20 (bList.drop  40) aList = true := by decide +kernel
private lemma ba_c3 : checkChunk 20 (bList.drop  60) aList = true := by decide +kernel
private lemma ba_c4 : checkChunk 20 (bList.drop  80) aList = true := by decide +kernel
private lemma ba_c5 : checkChunk 20 (bList.drop 100) aList = true := by decide +kernel
private lemma ba_c6 : checkChunk 20 (bList.drop 120) aList = true := by decide +kernel

private lemma checkChunk_spec (n : ℕ) (xs ys : List ℕ) (h : checkChunk n xs ys = true)
    (t : ℕ) (ht : t < n) : dotAcc (xs.drop t) ys 0 ≤ B_cert := by
  induction n generalizing xs t with
  | zero => omega
  | succ n ih =>
    cases xs with
    | nil => simp [dotAcc]
    | cons x xs =>
      simp only [checkChunk, Bool.and_eq_true, decide_eq_true_eq] at h
      cases t with
      | zero => exact h.1
      | succ t => exact ih xs h.2 t (by omega)

private lemma ab_drop_le (t : ℕ) : dotAcc (aList.drop t) bList 0 ≤ B_cert := by
  have hstep : ∀ q, checkChunk 20 (aList.drop (20 * q)) bList = true →
      20 * q ≤ t → t < 20 * q + 20 → dotAcc (aList.drop t) bList 0 ≤ B_cert := by
    intro q hq hlo hhi
    have h := checkChunk_spec 20 (aList.drop (20 * q)) bList hq (t - 20 * q) (by omega)
    rw [List.drop_drop, show 20 * q + (t - 20 * q) = t by omega] at h
    exact h
  by_cases h0 : t < 20  ; · exact hstep 0 ab_c0 (by omega) (by omega)
  by_cases h1 : t < 40  ; · exact hstep 1 ab_c1 (by omega) (by omega)
  by_cases h2 : t < 60  ; · exact hstep 2 ab_c2 (by omega) (by omega)
  by_cases h3 : t < 80  ; · exact hstep 3 ab_c3 (by omega) (by omega)
  by_cases h4 : t < 100 ; · exact hstep 4 ab_c4 (by omega) (by omega)
  by_cases h5 : t < 120 ; · exact hstep 5 ab_c5 (by omega) (by omega)
  by_cases h6 : t < 140 ; · exact hstep 6 ab_c6 (by omega) (by omega)
  have hnil : aList.drop t = [] := List.drop_eq_nil_iff.mpr (by rw [aList_len]; simp [K_cert]; omega)
  simp [hnil, dotAcc]

private lemma ba_drop_le (t : ℕ) : dotAcc (bList.drop t) aList 0 ≤ B_cert := by
  have hstep : ∀ q, checkChunk 20 (bList.drop (20 * q)) aList = true →
      20 * q ≤ t → t < 20 * q + 20 → dotAcc (bList.drop t) aList 0 ≤ B_cert := by
    intro q hq hlo hhi
    have h := checkChunk_spec 20 (bList.drop (20 * q)) aList hq (t - 20 * q) (by omega)
    rw [List.drop_drop, show 20 * q + (t - 20 * q) = t by omega] at h
    exact h
  by_cases h0 : t < 20  ; · exact hstep 0 ba_c0 (by omega) (by omega)
  by_cases h1 : t < 40  ; · exact hstep 1 ba_c1 (by omega) (by omega)
  by_cases h2 : t < 60  ; · exact hstep 2 ba_c2 (by omega) (by omega)
  by_cases h3 : t < 80  ; · exact hstep 3 ba_c3 (by omega) (by omega)
  by_cases h4 : t < 100 ; · exact hstep 4 ba_c4 (by omega) (by omega)
  by_cases h5 : t < 120 ; · exact hstep 5 ba_c5 (by omega) (by omega)
  by_cases h6 : t < 140 ; · exact hstep 6 ba_c6 (by omega) (by omega)
  have hnil : bList.drop t = [] := List.drop_eq_nil_iff.mpr (by rw [bList_len]; simp [K_cert]; omega)
  simp [hnil, dotAcc]

private lemma dotAcc_eq_add (xs ys : List ℕ) (acc : ℕ) :
    dotAcc xs ys acc = acc + dotAcc xs ys 0 := by
  induction xs generalizing ys acc with
  | nil => simp [dotAcc]
  | cons x xs ih =>
    cases ys with
    | nil => simp [dotAcc]
    | cons y ys =>
      simp only [dotAcc]
      rw [ih ys (acc + x * y), ih ys (0 + x * y)]
      omega

private lemma dotAcc_eq_sum (xs ys : List ℕ) :
    dotAcc xs ys 0 = ∑ k ∈ Finset.range (min xs.length ys.length), xs.getD k 0 * ys.getD k 0 := by
  induction xs generalizing ys with
  | nil => simp [dotAcc]
  | cons x xs ih =>
    cases ys with
    | nil => simp [dotAcc]
    | cons y ys =>
      simp only [dotAcc, Nat.zero_add, List.length_cons]
      rw [show min (xs.length + 1) (ys.length + 1) = min xs.length ys.length + 1 by omega]
      rw [dotAcc_eq_add, ih ys, Finset.sum_range_succ']
      simp [Nat.add_comm]

private lemma list_sum_eq_finset_sum (l : List ℕ) :
    l.sum = ∑ k ∈ Finset.range l.length, l.getD k 0 := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    rw [List.sum_cons, List.length_cons, Finset.sum_range_succ', ih]
    simp [Nat.add_comm]

private noncomputable def pBin (i : ℕ) : ℝ := (aList.getD i 0 : ℝ) / (D_cert : ℝ)

private lemma aList_getD_le_D (i : ℕ) : aList.getD i 0 ≤ D_cert := by
  by_cases hi : i < aList.length
  · have h := List.all_eq_true.mp aList_le_D
    have hmem : aList[i] ∈ aList := List.getElem_mem hi
    have hle : aList[i] ≤ D_cert := decide_eq_true_eq.mp (h _ hmem)
    simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi] using hle
  · simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_lt hi)]

private lemma bList_getD_eq (i : ℕ) (hi : i < K_cert) :
    bList.getD i 0 = D_cert - aList.getD i 0 := by
  have hiA : i < aList.length := aList_len.symm ▸ hi
  have hiB : i < bList.length := bList_len.symm ▸ hi
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem hiB, List.getElem?_eq_getElem hiA]
  simp only [Option.getD_some]
  have h := congrArg (fun l => l[i]?) bList_eq_sub
  rw [List.getElem?_eq_getElem hiB, List.getElem?_map, List.getElem?_eq_getElem hiA] at h
  exact Option.some.inj h

private lemma pBin_nonneg (i : ℕ) : 0 ≤ pBin i :=
  div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

private lemma pBin_le_one (i : ℕ) : pBin i ≤ 1 := by
  unfold pBin
  have hD : (0 : ℝ) < (D_cert : ℝ) := by norm_num [D_cert]
  rw [div_le_one hD]
  exact_mod_cast aList_getD_le_D i

private lemma one_sub_pBin_eq (i : ℕ) (hi : i < K_cert) :
    1 - pBin i = (bList.getD i 0 : ℝ) / (D_cert : ℝ) := by
  unfold pBin
  have hD : (D_cert : ℝ) ≠ 0 := by norm_num [D_cert]
  rw [bList_getD_eq i hi, Nat.cast_sub (aList_getD_le_D i)]
  field_simp

private lemma sum_pBin : ∑ i ∈ Finset.range K_cert, pBin i = (K_cert : ℝ) / 2 := by
  unfold pBin
  rw [← Finset.sum_div]
  have hsum : (∑ i ∈ Finset.range K_cert, (aList.getD i 0 : ℝ)) = (aList.sum : ℝ) := by
    rw [list_sum_eq_finset_sum, aList_len]
    push_cast; rfl
  rw [hsum]
  have h2 : (2 : ℝ) * (aList.sum : ℝ) = (K_cert : ℝ) * (D_cert : ℝ) := by
    exact_mod_cast aList_sum
  have hD : (D_cert : ℝ) ≠ 0 := by norm_num [D_cert]
  field_simp
  linarith

private lemma shift_bin_sum_le (s : ℤ) :
    ∑ i ∈ Finset.range K_cert,
      (if 0 ≤ (i : ℤ) - s ∧ (i : ℤ) - s < K_cert
       then pBin i * (1 - pBin ((i : ℤ) - s).toNat) else 0)
    ≤ (B_cert : ℝ) / ((D_cert : ℝ) ^ 2) := by
  have hDpos : (0 : ℝ) < (D_cert : ℝ) ^ 2 := by norm_num [D_cert]
  by_cases hs : 0 ≤ s
  · set t : ℕ := s.toNat
    have ht : (t : ℤ) = s := Int.toNat_of_nonneg hs
    have hdot : dotAcc (aList.drop t) bList 0 ≤ B_cert := ab_drop_le t
    rw [dotAcc_eq_sum] at hdot
    have hlen : min (aList.drop t).length bList.length = K_cert - t := by
      rw [List.length_drop, aList_len, bList_len]; omega
    rw [hlen] at hdot
    have hEq :
        ∑ i ∈ Finset.range K_cert,
          (if 0 ≤ (i : ℤ) - s ∧ (i : ℤ) - s < K_cert
           then pBin i * (1 - pBin ((i : ℤ) - s).toNat) else 0)
        = (∑ j ∈ Finset.range (K_cert - t),
            ((aList.drop t).getD j 0 * bList.getD j 0 : ℕ) : ℝ) / ((D_cert : ℝ) ^ 2) := by
      rw [Finset.sum_div]
      have hsub : ∀ i ∈ Finset.range K_cert,
          (if 0 ≤ (i : ℤ) - s ∧ (i : ℤ) - s < K_cert
           then pBin i * (1 - pBin ((i : ℤ) - s).toNat) else 0)
          = if t ≤ i then pBin i * (1 - pBin (i - t)) else 0 := by
        intro i hi
        have hiK : i < K_cert := Finset.mem_range.mp hi
        by_cases hti : t ≤ i
        · have hcond : 0 ≤ (i : ℤ) - s ∧ (i : ℤ) - s < K_cert := by omega
          have hto : ((i : ℤ) - s).toNat = i - t := by omega
          rw [if_pos hcond, if_pos hti, hto]
        · have hcond : ¬ (0 ≤ (i : ℤ) - s ∧ (i : ℤ) - s < K_cert) := by omega
          rw [if_neg hcond, if_neg hti]
      rw [Finset.sum_congr rfl hsub]
      rw [← Finset.sum_filter]
      refine Finset.sum_bij (fun i _ => i - t) ?_ ?_ ?_ ?_
      · intro i hi
        simp only [Finset.mem_filter, Finset.mem_range] at hi ⊢
        omega
      · intro i₁ hi₁ i₂ hi₂ h
        simp only [Finset.mem_filter, Finset.mem_range] at hi₁ hi₂
        omega
      · intro j hj
        simp only [Finset.mem_range] at hj
        refine ⟨j + t, ?_, by omega⟩
        simp only [Finset.mem_filter, Finset.mem_range]
        omega
      · intro i hi
        simp only [Finset.mem_filter, Finset.mem_range] at hi
        have hjK : i - t < K_cert := by omega
        rw [one_sub_pBin_eq (i - t) hjK, pBin, div_mul_div_comm, ← sq]
        have hdrop : (aList.drop t).getD (i - t) 0 = aList.getD i 0 := by
          have h1 : i - t < (aList.drop t).length := by rw [List.length_drop, aList_len]; omega
          have h2 : i < aList.length := by rw [aList_len]; omega
          rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
              List.getElem?_eq_getElem h1, List.getElem?_eq_getElem h2]
          simp only [Option.getD_some, List.getElem_drop]
          congr 1; omega
        rw [hdrop]; push_cast; rfl
    rw [hEq]
    exact div_le_div_of_nonneg_right (by exact_mod_cast hdot) (le_of_lt hDpos)
  · set t : ℕ := (-s).toNat
    have ht : (t : ℤ) = -s := Int.toNat_of_nonneg (by omega)
    have hdot : dotAcc (bList.drop t) aList 0 ≤ B_cert := ba_drop_le t
    rw [dotAcc_eq_sum] at hdot
    have hlen : min (bList.drop t).length aList.length = K_cert - t := by
      rw [List.length_drop, aList_len, bList_len]; omega
    rw [hlen] at hdot
    have hEq :
        ∑ i ∈ Finset.range K_cert,
          (if 0 ≤ (i : ℤ) - s ∧ (i : ℤ) - s < K_cert
           then pBin i * (1 - pBin ((i : ℤ) - s).toNat) else 0)
        = (∑ i ∈ Finset.range (K_cert - t),
            ((bList.drop t).getD i 0 * aList.getD i 0 : ℕ) : ℝ) / ((D_cert : ℝ) ^ 2) := by
      rw [Finset.sum_div]
      have hsub : ∀ i ∈ Finset.range K_cert,
          (if 0 ≤ (i : ℤ) - s ∧ (i : ℤ) - s < K_cert
           then pBin i * (1 - pBin ((i : ℤ) - s).toNat) else 0)
          = if i < K_cert - t then pBin i * (1 - pBin (i + t)) else 0 := by
        intro i hi
        have hiK : i < K_cert := Finset.mem_range.mp hi
        by_cases hit : i < K_cert - t
        · have hcond : 0 ≤ (i : ℤ) - s ∧ (i : ℤ) - s < K_cert := by omega
          have hto : ((i : ℤ) - s).toNat = i + t := by omega
          rw [if_pos hcond, if_pos hit, hto]
        · have hcond : ¬ (0 ≤ (i : ℤ) - s ∧ (i : ℤ) - s < K_cert) := by omega
          rw [if_neg hcond, if_neg hit]
      rw [Finset.sum_congr rfl hsub, ← Finset.sum_filter]
      have hfilt : (Finset.range K_cert).filter (fun i => i < K_cert - t) = Finset.range (K_cert - t) := by
        ext i; simp only [Finset.mem_filter, Finset.mem_range]; omega
      rw [hfilt]
      refine Finset.sum_congr rfl fun i hi => ?_
      have hit : i < K_cert - t := Finset.mem_range.mp hi
      have hjt : i + t < K_cert := by omega
      rw [one_sub_pBin_eq (i + t) hjt, pBin, div_mul_div_comm, ← sq]
      have hdrop : (bList.drop t).getD i 0 = bList.getD (i + t) 0 := by
        have h1 : i < (bList.drop t).length := by rw [List.length_drop, bList_len]; omega
        have h2 : i + t < bList.length := by rw [bList_len]; omega
        rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
            List.getElem?_eq_getElem h1, List.getElem?_eq_getElem h2]
        simp only [Option.getD_some, List.getElem_drop]
        congr 1; omega
      rw [hdrop]; push_cast; ring
    rw [hEq]
    exact div_le_div_of_nonneg_right (by exact_mod_cast hdot) (le_of_lt hDpos)

/-! ## Section 2: Elementary Finite-Sum Product Probability & 4th-Moment Concentration -/

private noncomputable def bitW (p : ℝ) (b : Bool) : ℝ := if b then p else 1 - p

private lemma bitW_nonneg {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) (b : Bool) : 0 ≤ bitW p b := by
  cases b <;> simp [bitW] <;> linarith

private lemma sum_bitW (p : ℝ) : ∑ b : Bool, bitW p b = 1 := by
  simp [bitW]

private noncomputable def pmf {n : ℕ} (p : Fin n → ℝ) (ω : Fin n → Bool) : ℝ :=
  ∏ x : Fin n, bitW (p x) (ω x)

private noncomputable def expect {n : ℕ} (p : Fin n → ℝ) (f : (Fin n → Bool) → ℝ) : ℝ :=
  ∑ ω : Fin n → Bool, pmf p ω * f ω

private lemma pmf_nonneg {n : ℕ} {p : Fin n → ℝ} (hp : ∀ x, 0 ≤ p x ∧ p x ≤ 1)
    (ω : Fin n → Bool) : 0 ≤ pmf p ω :=
  Finset.prod_nonneg fun x _ => bitW_nonneg (hp x).1 (hp x).2 (ω x)

private lemma sum_pmf_subtype {α : Type*} [Fintype α] [DecidableEq α] (q : α → ℝ) :
    ∑ ω : α → Bool, ∏ x : α, bitW (q x) (ω x) = 1 := by
  rw [← Fintype.prod_sum (fun x b => bitW (q x) b)]
  simp [bitW]

private lemma sum_pmf {n : ℕ} (p : Fin n → ℝ) : ∑ ω : Fin n → Bool, pmf p ω = 1 :=
  sum_pmf_subtype p

private lemma expect_const {n : ℕ} (p : Fin n → ℝ) (c : ℝ) :
    expect p (fun _ => c) = c := by
  unfold expect
  rw [← Finset.sum_mul, sum_pmf, one_mul]

private lemma expect_add {n : ℕ} (p : Fin n → ℝ) (f g : (Fin n → Bool) → ℝ) :
    expect p (fun ω => f ω + g ω) = expect p f + expect p g := by
  unfold expect
  simp_rw [mul_add, Finset.sum_add_distrib]

private lemma expect_sub {n : ℕ} (p : Fin n → ℝ) (f g : (Fin n → Bool) → ℝ) :
    expect p (fun ω => f ω - g ω) = expect p f - expect p g := by
  unfold expect
  simp_rw [mul_sub, Finset.sum_sub_distrib]

private lemma expect_sum {n : ℕ} {ι : Type*} (s : Finset ι) (p : Fin n → ℝ)
    (f : ι → (Fin n → Bool) → ℝ) :
    expect p (fun ω => ∑ i ∈ s, f i ω) = ∑ i ∈ s, expect p (f i) := by
  unfold expect
  simp_rw [Finset.mul_sum]
  exact Finset.sum_comm

private lemma expect_mono {n : ℕ} {p : Fin n → ℝ} (hp : ∀ x, 0 ≤ p x ∧ p x ≤ 1)
    {f g : (Fin n → Bool) → ℝ} (hfg : ∀ ω, f ω ≤ g ω) :
    expect p f ≤ expect p g :=
  Finset.sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left (hfg ω) (pmf_nonneg hp ω)

private def DependsOn {n : ℕ} (S : Finset (Fin n)) (f : (Fin n → Bool) → ℝ) : Prop :=
  ∀ ω₁ ω₂, (∀ x ∈ S, ω₁ x = ω₂ x) → f ω₁ = f ω₂

private lemma expect_mul_of_disjoint {n : ℕ} (p : Fin n → ℝ) (S : Finset (Fin n))
    {f g : (Fin n → Bool) → ℝ}
    (hf : DependsOn S f) (hg : DependsOn Sᶜ g) :
    expect p (fun ω => f ω * g ω) = expect p f * expect p g := by
  classical
  let P : Fin n → Prop := fun x => x ∈ S
  let e : (Fin n → Bool) ≃ ({x : Fin n // P x} → Bool) × ({x : Fin n // ¬ P x} → Bool) :=
    Equiv.piEquivPiSubtypeProd P (fun _ => Bool)
  let pmf₁ (ω₁ : {x : Fin n // P x} → Bool) : ℝ := ∏ x, bitW (p x.1) (ω₁ x)
  let pmf₂ (ω₂ : {x : Fin n // ¬ P x} → Bool) : ℝ := ∏ x, bitW (p x.1) (ω₂ x)
  let f₁ (ω₁ : {x : Fin n // P x} → Bool) : ℝ :=
    f (fun x => if hx : P x then ω₁ ⟨x, hx⟩ else false)
  let g₂ (ω₂ : {x : Fin n // ¬ P x} → Bool) : ℝ :=
    g (fun x => if hx : ¬ P x then ω₂ ⟨x, hx⟩ else false)
  have hpmf : ∀ ω, pmf p ω = pmf₁ (e ω).1 * pmf₂ (e ω).2 := by
    intro ω
    change ∏ x : Fin n, bitW (p x) (ω x) =
      (∏ x : {x : Fin n // P x}, bitW (p x.1) (ω x.1)) *
      (∏ x : {x : Fin n // ¬ P x}, bitW (p x.1) (ω x.1))
    convert (Fintype.prod_subtype_mul_prod_subtype P (fun x => bitW (p x) (ω x))).symm
  have hf_eq : ∀ ω, f ω = f₁ (e ω).1 := fun ω =>
    hf ω _ fun x hx => by
      have hP : P x := hx
      simp [e, hP]
  have hg_eq : ∀ ω, g ω = g₂ (e ω).2 := fun ω =>
    hg ω _ fun x hx => by
      have hxn : ¬ P x := Finset.mem_compl.mp hx
      simp [e, hxn]
  have hsum1 : ∑ ω₁, pmf₁ ω₁ = 1 := sum_pmf_subtype (fun x : {x : Fin n // P x} => p x.1)
  have hsum2 : ∑ ω₂, pmf₂ ω₂ = 1 := sum_pmf_subtype (fun x : {x : Fin n // ¬ P x} => p x.1)
  have calc_prod : ∀ (u : ({x : Fin n // P x} → Bool) → ℝ)
      (v : ({x : Fin n // ¬ P x} → Bool) → ℝ),
      (∑ ω : Fin n → Bool, pmf p ω * (u (e ω).1 * v (e ω).2))
      = (∑ ω₁, pmf₁ ω₁ * u ω₁) * (∑ ω₂, pmf₂ ω₂ * v ω₂) := by
    intro u v
    have hrew : ∀ ω, pmf p ω * (u (e ω).1 * v (e ω).2) =
        (pmf₁ (e ω).1 * u (e ω).1) * (pmf₂ (e ω).2 * v (e ω).2) := by
      intro ω; rw [hpmf ω]; ring
    simp_rw [hrew]
    rw [Equiv.sum_comp e (fun q => (pmf₁ q.1 * u q.1) * (pmf₂ q.2 * v q.2))]
    rw [Fintype.sum_prod_type]
    dsimp only
    simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
  have hFG : expect p (fun ω => f ω * g ω) = (∑ ω₁, pmf₁ ω₁ * f₁ ω₁) * (∑ ω₂, pmf₂ ω₂ * g₂ ω₂) := by
    unfold expect
    simp_rw [hf_eq, hg_eq]
    exact calc_prod f₁ g₂
  have hF : expect p f = ∑ ω₁, pmf₁ ω₁ * f₁ ω₁ := by
    have := calc_prod f₁ (fun _ => 1)
    simp only [mul_one, hsum2] at this
    unfold expect; simpa [hf_eq] using this
  have hG : expect p g = ∑ ω₂, pmf₂ ω₂ * g₂ ω₂ := by
    have := calc_prod (fun _ => 1) g₂
    simp only [one_mul, mul_one, hsum1] at this
    unfold expect; simpa [hg_eq] using this
  rw [hFG, hF, hG]

private lemma expect_ind_single {n : ℕ} (p : Fin n → ℝ) (x : Fin n) :
    expect p (fun ω => if ω x then (1 : ℝ) else 0) = p x := by
  classical
  let P : Fin n → Prop := fun y => y = x
  let e : (Fin n → Bool) ≃ ({y : Fin n // P y} → Bool) × ({y : Fin n // ¬ P y} → Bool) :=
    Equiv.piEquivPiSubtypeProd P (fun _ => Bool)
  have hrew : ∀ ω : Fin n → Bool,
      pmf p ω * (if ω x then (1 : ℝ) else 0) =
        ((∏ y : {y : Fin n // P y}, bitW (p y.1) ((e ω).1 y)) *
          (if (e ω).1 ⟨x, rfl⟩ then (1 : ℝ) else 0)) *
        (∏ y : {y : Fin n // ¬ P y}, bitW (p y.1) ((e ω).2 y)) := by
    intro ω
    have hp : pmf p ω =
        (∏ y : {y : Fin n // P y}, bitW (p y.1) (ω y.1)) *
        (∏ y : {y : Fin n // ¬ P y}, bitW (p y.1) (ω y.1)) := by
      unfold pmf
      convert (Fintype.prod_subtype_mul_prod_subtype P (fun y => bitW (p y) (ω y))).symm
    rw [hp]
    change ((∏ y : {y : Fin n // P y}, bitW (p y.1) (ω y.1)) *
      (∏ y : {y : Fin n // ¬ P y}, bitW (p y.1) (ω y.1))) * (if ω x then (1 : ℝ) else 0) =
      ((∏ y : {y : Fin n // P y}, bitW (p y.1) (ω y.1)) * (if ω x then (1 : ℝ) else 0)) *
      (∏ y : {y : Fin n // ¬ P y}, bitW (p y.1) (ω y.1))
    ring
  unfold expect
  simp_rw [hrew]
  rw [Equiv.sum_comp e (fun q =>
    ((∏ y : {y : Fin n // P y}, bitW (p y.1) (q.1 y)) *
      (if q.1 ⟨x, rfl⟩ then (1 : ℝ) else 0)) *
    (∏ y : {y : Fin n // ¬ P y}, bitW (p y.1) (q.2 y)))]
  rw [Fintype.sum_prod_type]
  have hfac : (∑ q₁ : {y : Fin n // P y} → Bool, ∑ q₂ : {y : Fin n // ¬ P y} → Bool,
      ((∏ y : {y : Fin n // P y}, bitW (p y.1) (q₁ y)) *
        (if q₁ ⟨x, rfl⟩ then (1 : ℝ) else 0)) *
      (∏ y : {y : Fin n // ¬ P y}, bitW (p y.1) (q₂ y)))
      = (∑ q₁ : {y : Fin n // P y} → Bool,
          (∏ y : {y : Fin n // P y}, bitW (p y.1) (q₁ y)) *
          (if q₁ ⟨x, rfl⟩ then (1 : ℝ) else 0)) *
        (∑ q₂ : {y : Fin n // ¬ P y} → Bool,
          ∏ y : {y : Fin n // ¬ P y}, bitW (p y.1) (q₂ y)) := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun q₁ _ => ?_
    rw [Finset.mul_sum]
  change (∑ q₁ : {y : Fin n // P y} → Bool, ∑ q₂ : {y : Fin n // ¬ P y} → Bool, _) = p x
  rw [hfac, sum_pmf_subtype, mul_one]
  let e1 : ({y : Fin n // P y} → Bool) ≃ Bool :=
    { toFun := fun f => f ⟨x, rfl⟩
      invFun := fun b _ => b
      left_inv := fun f => by funext ⟨y, hy⟩; have hy' : y = x := hy; subst hy'; rfl
      right_inv := fun _ => rfl }
  rw [← Equiv.sum_comp e1.symm]
  have hprod1 : ∀ b : Bool, (∏ y : {y : Fin n // P y}, bitW (p y.1) (e1.symm b y)) = bitW (p x) b := by
    intro b
    let _ : Unique {y : Fin n // P y} := ⟨⟨⟨x, rfl⟩⟩, fun ⟨y, hy⟩ => Subtype.ext hy⟩
    rw [Fintype.prod_unique]
    rfl
  simp_rw [hprod1]
  have he1 : ∀ b : Bool, e1.symm b ⟨x, rfl⟩ = b := fun _ => rfl
  simp_rw [he1]
  simp [bitW]

private lemma expect_ind_pair {n : ℕ} (p : Fin n → ℝ) {x y : Fin n} (hxy : x ≠ y) :
    expect p (fun ω => (if ω x then (1 : ℝ) else 0) * (if !ω y then (1 : ℝ) else 0))
    = p x * (1 - p y) := by
  have h1 : DependsOn {x} (fun ω : Fin n → Bool => if ω x then (1 : ℝ) else 0) :=
    fun ω₁ ω₂ h => by dsimp only; rw [h x (Finset.mem_singleton_self x)]
  have h2 : DependsOn ({x} : Finset (Fin n))ᶜ (fun ω : Fin n → Bool => if !ω y then (1 : ℝ) else 0) :=
    fun ω₁ ω₂ h => by
      dsimp only
      have hy : y ∈ ({x} : Finset (Fin n))ᶜ := by simp [hxy.symm]
      rw [h y hy]
  rw [expect_mul_of_disjoint p {x} h1 h2, expect_ind_single]
  have hnot : (fun ω : Fin n → Bool => if !ω y then (1 : ℝ) else 0) =
      fun ω => 1 - (if ω y then (1 : ℝ) else 0) := by
    funext ω; cases ω y <;> simp
  rw [hnot, expect_sub, expect_const, expect_ind_single]

private lemma expect_sum_pow_four_le {n : ℕ} {ι : Type*} [DecidableEq ι]
    (p : Fin n → ℝ) (hp : ∀ x, 0 ≤ p x ∧ p x ≤ 1)
    (I : Finset ι) (supp : ι → Finset (Fin n)) (Z : ι → (Fin n → Bool) → ℝ)
    (hdisj : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → Disjoint (supp i) (supp j))
    (hdep : ∀ i ∈ I, DependsOn (supp i) (Z i))
    (hmean : ∀ i ∈ I, expect p (Z i) = 0)
    (hbdd : ∀ i ∈ I, ∀ ω, |Z i ω| ≤ 1) :
    expect p (fun ω => (∑ i ∈ I, Z i ω) ^ 4) ≤ 3 * (I.card : ℝ) ^ 2 := by
  classical
  have hexpand : ∀ ω, (∑ i ∈ I, Z i ω) ^ 4 =
      ∑ q ∈ (((I ×ˢ I) ×ˢ I) ×ˢ I),
        Z q.1.1.1 ω * Z q.1.1.2 ω * Z q.1.2 ω * Z q.2 ω := by
    intro ω
    rw [pow_succ, pow_succ, pow_succ, pow_one]
    rw [Finset.sum_product, Finset.sum_product, Finset.sum_product]
    dsimp only
    simp only [Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i₁ _ =>
      Finset.sum_congr rfl fun i₂ _ =>
      Finset.sum_congr rfl fun i₃ _ =>
      Finset.sum_congr rfl fun i₄ _ => by ring
  simp_rw [hexpand]
  rw [expect_sum]
  let Q := ((I ×ˢ I) ×ˢ I) ×ˢ I
  let good (q : ((ι × ι) × ι) × ι) : Prop :=
    (q.1.1.1 = q.1.1.2 ∧ q.1.2 = q.2) ∨
    (q.1.1.1 = q.1.2 ∧ q.1.1.2 = q.2) ∨
    (q.1.1.1 = q.2 ∧ q.1.1.2 = q.1.2)
  have hzero : ∀ q ∈ Q, ¬ good q →
      expect p (fun ω => Z q.1.1.1 ω * Z q.1.1.2 ω * Z q.1.2 ω * Z q.2 ω) = 0 := by
    intro ⟨⟨⟨i₁, i₂⟩, i₃⟩, i₄⟩ hq hng
    simp only [Q, Finset.mem_product] at hq
    obtain ⟨⟨⟨hi₁, hi₂⟩, hi₃⟩, hi₄⟩ := hq
    have hsplit : ∀ (a b c d : ι), a ∈ I → b ∈ I → c ∈ I → d ∈ I →
        a ≠ b → a ≠ c → a ≠ d →
        expect p (fun ω => Z a ω * (Z b ω * Z c ω * Z d ω)) = 0 := by
      intro a b c d ha hb hc hd hab hac had
      have hdepR : DependsOn (supp a)ᶜ (fun ω => Z b ω * Z c ω * Z d ω) := by
        intro ω₁ ω₂ h
        dsimp only
        have hsub : ∀ j ∈ I, a ≠ j → Z j ω₁ = Z j ω₂ := by
          intro j hj haj
          apply hdep j hj
          intro x hx
          exact h x (Finset.mem_compl.mpr (Finset.disjoint_right.mp (hdisj a ha j hj haj) hx))
        rw [hsub b hb hab, hsub c hc hac, hsub d hd had]
      rw [expect_mul_of_disjoint p (supp a) (hdep a ha) hdepR, hmean a ha, zero_mul]
    by_cases h12 : i₁ = i₂
    · by_cases h13 : i₁ = i₃
      · have h41 : i₄ ≠ i₁ := by intro h; apply hng; left; exact ⟨h12, by rw [← h13, h]⟩
        have h42 : i₄ ≠ i₂ := by rwa [← h12]
        have h43 : i₄ ≠ i₃ := by rwa [← h13]
        have hrew : (fun ω => Z i₁ ω * Z i₂ ω * Z i₃ ω * Z i₄ ω) =
            fun ω => Z i₄ ω * (Z i₁ ω * Z i₂ ω * Z i₃ ω) := by funext ω; ring
        rw [hrew]; exact hsplit i₄ i₁ i₂ i₃ hi₄ hi₁ hi₂ hi₃ h41 h42 h43
      · have h34 : i₃ ≠ i₄ := by intro h; apply hng; left; exact ⟨h12, h⟩
        have h31 : i₃ ≠ i₁ := Ne.symm h13
        have h32 : i₃ ≠ i₂ := by rwa [← h12]
        have hrew : (fun ω => Z i₁ ω * Z i₂ ω * Z i₃ ω * Z i₄ ω) =
            fun ω => Z i₃ ω * (Z i₁ ω * Z i₂ ω * Z i₄ ω) := by funext ω; ring
        rw [hrew]; exact hsplit i₃ i₁ i₂ i₄ hi₃ hi₁ hi₂ hi₄ h31 h32 h34
    · by_cases h13 : i₁ = i₃
      · have h24 : i₂ ≠ i₄ := by intro h; apply hng; right; left; exact ⟨h13, h⟩
        have h21 : i₂ ≠ i₁ := Ne.symm h12
        have h23 : i₂ ≠ i₃ := by rwa [← h13]
        have hrew : (fun ω => Z i₁ ω * Z i₂ ω * Z i₃ ω * Z i₄ ω) =
            fun ω => Z i₂ ω * (Z i₁ ω * Z i₃ ω * Z i₄ ω) := by funext ω; ring
        rw [hrew]; exact hsplit i₂ i₁ i₃ i₄ hi₂ hi₁ hi₃ hi₄ h21 h23 h24
      · by_cases h14 : i₁ = i₄
        · have h23 : i₂ ≠ i₃ := by intro h; apply hng; right; right; exact ⟨h14, h⟩
          have h21 : i₂ ≠ i₁ := Ne.symm h12
          have h24 : i₂ ≠ i₄ := by rwa [← h14]
          have hrew : (fun ω => Z i₁ ω * Z i₂ ω * Z i₃ ω * Z i₄ ω) =
              fun ω => Z i₂ ω * (Z i₁ ω * Z i₃ ω * Z i₄ ω) := by funext ω; ring
          rw [hrew]; exact hsplit i₂ i₁ i₃ i₄ hi₂ hi₁ hi₃ hi₄ h21 h23 h24
        · have hrew : (fun ω => Z i₁ ω * Z i₂ ω * Z i₃ ω * Z i₄ ω) =
              fun ω => Z i₁ ω * (Z i₂ ω * Z i₃ ω * Z i₄ ω) := by funext ω; ring
          rw [hrew]; exact hsplit i₁ i₂ i₃ i₄ hi₁ hi₂ hi₃ hi₄ h12 h13 h14
  have hle1 : ∀ q ∈ Q, expect p (fun ω => Z q.1.1.1 ω * Z q.1.1.2 ω * Z q.1.2 ω * Z q.2 ω) ≤ 1 := by
    intro ⟨⟨⟨i₁, i₂⟩, i₃⟩, i₄⟩ hq
    simp only [Q, Finset.mem_product] at hq
    obtain ⟨⟨⟨hi₁, hi₂⟩, hi₃⟩, hi₄⟩ := hq
    calc expect p (fun ω => Z i₁ ω * Z i₂ ω * Z i₃ ω * Z i₄ ω)
        ≤ expect p (fun _ => 1) := expect_mono hp fun ω => by
            have habs : |Z i₁ ω * Z i₂ ω * Z i₃ ω * Z i₄ ω| ≤ 1 := by
              rw [abs_mul, abs_mul, abs_mul]
              have h12 : |Z i₁ ω| * |Z i₂ ω| ≤ 1 :=
                mul_le_one₀ (hbdd i₁ hi₁ ω) (abs_nonneg _) (hbdd i₂ hi₂ ω)
              have h123 : |Z i₁ ω| * |Z i₂ ω| * |Z i₃ ω| ≤ 1 :=
                mul_le_one₀ h12 (abs_nonneg _) (hbdd i₃ hi₃ ω)
              exact mul_le_one₀ h123 (abs_nonneg _) (hbdd i₄ hi₄ ω)
            exact (abs_le.mp habs).2
      _ = 1 := expect_const p 1
  have hsum_le :
      ∑ q ∈ Q, expect p (fun ω => Z q.1.1.1 ω * Z q.1.1.2 ω * Z q.1.2 ω * Z q.2 ω)
      ≤ ((Q.filter good).card : ℝ) := by
    calc ∑ q ∈ Q, expect p (fun ω => Z q.1.1.1 ω * Z q.1.1.2 ω * Z q.1.2 ω * Z q.2 ω)
        = ∑ q ∈ Q.filter good, expect p (fun ω => Z q.1.1.1 ω * Z q.1.1.2 ω * Z q.1.2 ω * Z q.2 ω) := by
          symm
          exact Finset.sum_subset (Finset.filter_subset _ _) fun q hq hng =>
            hzero q hq (by simpa [hq] using hng)
      _ ≤ ∑ _q ∈ Q.filter good, (1 : ℝ) :=
          Finset.sum_le_sum fun q hq => hle1 q (Finset.mem_filter.mp hq).1
      _ = ((Q.filter good).card : ℝ) := by simp
  refine hsum_le.trans ?_
  have hcard : (Q.filter good).card ≤ 3 * I.card ^ 2 := by
    let S₁ := (I ×ˢ I).image (fun p : ι × ι => (((p.1, p.1), p.2), p.2))
    let S₂ := (I ×ˢ I).image (fun p : ι × ι => (((p.1, p.2), p.1), p.2))
    let S₃ := (I ×ˢ I).image (fun p : ι × ι => (((p.1, p.2), p.2), p.1))
    have hsub : Q.filter good ⊆ S₁ ∪ (S₂ ∪ S₃) := by
      intro ⟨⟨⟨i₁, i₂⟩, i₃⟩, i₄⟩ hq
      simp only [Finset.mem_filter, Q, Finset.mem_product, good] at hq
      obtain ⟨⟨⟨⟨hi₁, hi₂⟩, hi₃⟩, hi₄⟩, hgd⟩ := hq
      rcases hgd with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨(i₁, i₃), Finset.mem_product.mpr ⟨hi₁, hi₃⟩, rfl⟩)
      · exact Finset.mem_union_right _ (Finset.mem_union_left _
          (Finset.mem_image.mpr ⟨(i₁, i₂), Finset.mem_product.mpr ⟨hi₁, hi₂⟩, rfl⟩))
      · exact Finset.mem_union_right _ (Finset.mem_union_right _
          (Finset.mem_image.mpr ⟨(i₁, i₂), Finset.mem_product.mpr ⟨hi₁, hi₂⟩, rfl⟩))
    calc (Q.filter good).card
        ≤ (S₁ ∪ (S₂ ∪ S₃)).card := Finset.card_le_card hsub
      _ ≤ S₁.card + (S₂ ∪ S₃).card := Finset.card_union_le _ _
      _ ≤ S₁.card + (S₂.card + S₃.card) := Nat.add_le_add_left (Finset.card_union_le _ _) _
      _ ≤ (I ×ˢ I).card + ((I ×ˢ I).card + (I ×ˢ I).card) := by
          gcongr <;> exact Finset.card_image_le
      _ = 3 * I.card ^ 2 := by simp [Finset.card_product]; ring
  exact_mod_cast hcard

private lemma markov_fourth {n : ℕ} {p : Fin n → ℝ} (hp : ∀ x, 0 ≤ p x ∧ p x ≤ 1)
    (f : (Fin n → Bool) → ℝ) {t B4 : ℝ} (ht : 0 < t)
    (hm : expect p (fun ω => (f ω) ^ 4) ≤ B4) :
    ∑ ω ∈ Finset.univ.filter (fun ω => t < |f ω|), pmf p ω ≤ B4 / t ^ 4 := by
  have ht4 : 0 < t ^ 4 := pow_pos ht 4
  rw [le_div_iff₀ ht4]
  calc (∑ ω ∈ Finset.univ.filter (fun ω => t < |f ω|), pmf p ω) * t ^ 4
      = ∑ ω ∈ Finset.univ.filter (fun ω => t < |f ω|), pmf p ω * t ^ 4 := Finset.sum_mul ..
    _ ≤ ∑ ω ∈ Finset.univ.filter (fun ω => t < |f ω|), pmf p ω * (f ω) ^ 4 := by
        refine Finset.sum_le_sum fun ω hω => ?_
        have hlt : t < |f ω| := (Finset.mem_filter.mp hω).2
        have hpow : t ^ 4 ≤ (f ω) ^ 4 := by
          have hsq : t ^ 2 ≤ (f ω) ^ 2 := by
            have habs : |t| ≤ |f ω| := by rw [abs_of_pos ht]; exact le_of_lt hlt
            exact sq_le_sq.mpr habs
          nlinarith [sq_nonneg t, sq_nonneg (f ω)]
        exact mul_le_mul_of_nonneg_left hpow (pmf_nonneg hp ω)
    _ ≤ ∑ ω : Fin n → Bool, pmf p ω * (f ω) ^ 4 := by
        refine Finset.sum_le_univ_sum_of_nonneg fun ω =>
          mul_nonneg (pmf_nonneg hp ω) (by
            have h4 : (f ω) ^ 4 = ((f ω) ^ 2) ^ 2 := by ring
            rw [h4]; exact sq_nonneg _)
    _ ≤ B4 := hm

/-! ## Section 3: Probability Profile & Expected Overlap Bound -/

private noncomputable def prof (N : ℕ) (x : Fin (2 * N)) : ℝ :=
  let m := (2 * N) / K_cert
  if x.val < K_cert * m then pBin (x.val / m) else (1 : ℝ) / 2

private lemma prof_bounds (N : ℕ) (x : Fin (2 * N)) : 0 ≤ prof N x ∧ prof N x ≤ 1 := by
  unfold prof; dsimp only
  split_ifs
  · exact ⟨pBin_nonneg _, pBin_le_one _⟩
  · constructor <;> norm_num

set_option linter.constructorNameAsVariable false in
private lemma sum_prof (N : ℕ) (hN : K_cert ≤ 2 * N) :
    ∑ x : Fin (2 * N), prof N x = (N : ℝ) := by
  set m := (2 * N) / K_cert
  have hm_pos : 0 < m := Nat.div_pos hN (by norm_num [K_cert])
  have hKm_le : K_cert * m ≤ 2 * N := Nat.mul_div_le (2 * N) K_cert
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun x : Fin (2 * N) => x.val < K_cert * m)]
  have h1 : ∑ x ∈ Finset.univ.filter (fun x : Fin (2 * N) => x.val < K_cert * m), prof N x
      = (K_cert * m : ℝ) / 2 := by
    have hcongr : ∀ x ∈ Finset.univ.filter (fun x : Fin (2 * N) => x.val < K_cert * m),
        prof N x = pBin (x.val / m) := by
      intro x hx; simp [prof, m, (Finset.mem_filter.mp hx).2]
    rw [Finset.sum_congr rfl hcongr]
    have hbij :
        ∑ x ∈ Finset.univ.filter (fun x : Fin (2 * N) => x.val < K_cert * m), pBin (x.val / m)
        = ∑ q ∈ (Finset.range K_cert) ×ˢ (Finset.range m), pBin q.1 := by
      refine Finset.sum_bij (fun x _ => (x.val / m, x.val % m)) ?_ ?_ ?_ ?_
      · intro x hx
        have hlt : x.val < K_cert * m := (Finset.mem_filter.mp hx).2
        simp only [Finset.mem_product, Finset.mem_range]
        exact ⟨Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm m K_cert]; exact hlt), Nat.mod_lt _ hm_pos⟩
      · intro x₁ _ x₂ _ h
        simp only [Prod.mk.injEq] at h
        apply Fin.ext
        have e1 := Nat.div_add_mod x₁.val m
        have e2 := Nat.div_add_mod x₂.val m
        rw [← e1, ← e2, h.1, h.2]
      · intro ⟨i, u⟩ hq
        simp only [Finset.mem_product, Finset.mem_range] at hq
        have hval : i * m + u < K_cert * m := by
          have : i + 1 ≤ K_cert := hq.1
          nlinarith
        refine ⟨⟨i * m + u, lt_of_lt_of_le hval hKm_le⟩, ?_, ?_⟩
        · simp [hval]
        · ext
          · simp only
            rw [Nat.add_comm, Nat.add_mul_div_right _ _ hm_pos, Nat.div_eq_of_lt hq.2, zero_add]
          · simp only
            rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hq.2]
      · intro _ _; rfl
    rw [hbij, Finset.sum_product]
    dsimp only
    simp_rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← Finset.mul_sum, sum_pBin]
    ring
  have h2 : ∑ x ∈ Finset.univ.filter (fun x : Fin (2 * N) => ¬ x.val < K_cert * m), prof N x
      = ((2 * N - K_cert * m : ℕ) : ℝ) / 2 := by
    have hcongr : ∀ x ∈ Finset.univ.filter (fun x : Fin (2 * N) => ¬ x.val < K_cert * m),
        prof N x = (1 : ℝ) / 2 := by
      intro x hx; simp [prof, m, (Finset.mem_filter.mp hx).2]
    rw [Finset.sum_congr rfl hcongr, Finset.sum_const, nsmul_eq_mul]
    have hcard : (Finset.univ.filter (fun x : Fin (2 * N) => ¬ x.val < K_cert * m)).card =
        2 * N - K_cert * m := by
      have htot := Finset.sum_filter_add_sum_filter_not
        (Finset.univ : Finset (Fin (2 * N))) (fun x : Fin (2 * N) => x.val < K_cert * m) (fun _ => (1 : ℕ))
      simp only [Finset.sum_const, smul_eq_mul, mul_one, Finset.card_univ, Fintype.card_fin] at htot
      have hlt_card : (Finset.univ.filter (fun x : Fin (2 * N) => x.val < K_cert * m)).card = K_cert * m := by
        conv_rhs => rw [← Finset.card_range (K_cert * m)]
        refine Finset.card_bij (fun (x : Fin (2 * N)) _ => x.val) ?_ ?_ ?_
        · intro x hx; exact Finset.mem_range.mpr (Finset.mem_filter.mp hx).2
        · intro x₁ _ x₂ _ h; exact Fin.ext h
        · intro j hj
          have hlt := Finset.mem_range.mp hj
          exact ⟨⟨j, lt_of_lt_of_le hlt hKm_le⟩, by simp [hlt], rfl⟩
      omega
    rw [hcard]; ring
  rw [h1, h2, Nat.cast_sub hKm_le]
  push_cast; ring

private lemma expected_overlap_le (N : ℕ) (hN : K_cert ≤ 2 * N) (k : ℤ) :
    ∑ x : Fin (2 * N),
      (if h : 0 ≤ (x.val : ℤ) - k ∧ (x.val : ℤ) - k < 2 * N
       then prof N x * (1 - prof N ⟨((x.val : ℤ) - k).toNat, by omega⟩) else 0)
    ≤ erdos_36.variants.upper.answer * (N : ℝ) + 2 * (K_cert : ℝ) := by
  set m := (2 * N) / K_cert
  have hm_pos : 0 < m := Nat.div_pos hN (by norm_num [K_cert])
  have hKm_le : K_cert * m ≤ 2 * N := Nat.mul_div_le (2 * N) K_cert
  have hrem_lt : 2 * N - K_cert * m < K_cert := by
    have hdiv : K_cert * m + 2 * N % K_cert = 2 * N := Nat.div_add_mod (2 * N) K_cert
    have hmod := Nat.mod_lt (2 * N) (show 0 < K_cert by norm_num [K_cert])
    omega
  let isMain (x : Fin (2 * N)) : Prop :=
    x.val < K_cert * m ∧ 0 ≤ (x.val : ℤ) - k ∧ (x.val : ℤ) - k < K_cert * m
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ isMain]
  have htail :
      ∑ x ∈ Finset.univ.filter (fun x : Fin (2 * N) => ¬ isMain x),
        (if h : 0 ≤ (x.val : ℤ) - k ∧ (x.val : ℤ) - k < 2 * N
         then prof N x * (1 - prof N ⟨((x.val : ℤ) - k).toNat, by omega⟩) else 0)
      ≤ 2 * (K_cert : ℝ) := by
    let T1 := Finset.univ.filter (fun x : Fin (2 * N) => K_cert * m ≤ x.val)
    let T2 := Finset.univ.filter (fun x : Fin (2 * N) =>
      (K_cert * m : ℤ) ≤ (x.val : ℤ) - k ∧ (x.val : ℤ) - k < 2 * N)
    have hle_ind : ∀ x ∈ Finset.univ.filter (fun x : Fin (2 * N) => ¬ isMain x),
        (if h : 0 ≤ (x.val : ℤ) - k ∧ (x.val : ℤ) - k < 2 * N
         then prof N x * (1 - prof N ⟨((x.val : ℤ) - k).toNat, by omega⟩) else 0)
        ≤ if x ∈ T1 ∪ T2 then (1 : ℝ) else 0 := by
      intro x hx
      have hnm : ¬ isMain x := (Finset.mem_filter.mp hx).2
      split_ifs with h1 h2
      · have hb1 := prof_bounds N x
        have hb2 := prof_bounds N ⟨((x.val : ℤ) - k).toNat, by omega⟩
        nlinarith
      · exfalso; apply h2
        by_cases hxK : x.val < K_cert * m
        · apply Finset.mem_union_right
          simp only [T2, Finset.mem_filter, Finset.mem_univ, true_and]
          have : ¬ ((x.val : ℤ) - k < K_cert * m) := fun hlt => hnm ⟨hxK, h1.1, hlt⟩
          omega
        · apply Finset.mem_union_left
          simp only [T1, Finset.mem_filter, Finset.mem_univ, true_and]; omega
      · norm_num
      · rfl
    calc _ ≤ ∑ x ∈ Finset.univ.filter (fun x : Fin (2 * N) => ¬ isMain x),
              if x ∈ T1 ∪ T2 then (1 : ℝ) else 0 := Finset.sum_le_sum hle_ind
      _ ≤ ∑ x : Fin (2 * N), if x ∈ T1 ∪ T2 then (1 : ℝ) else 0 :=
          Finset.sum_le_univ_sum_of_nonneg fun x => by split_ifs <;> norm_num
      _ = ((T1 ∪ T2).card : ℝ) := by
          simp only [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul, mul_one]
      _ ≤ ((T1.card + T2.card : ℕ) : ℝ) := by exact_mod_cast Finset.card_union_le T1 T2
      _ ≤ 2 * (K_cert : ℝ) := by
          have hT1 : T1.card ≤ K_cert := by
            have : T1.card ≤ 2 * N - K_cert * m := by
              calc T1.card ≤ (Finset.Ico (K_cert * m) (2 * N)).card := by
                    refine Finset.card_le_card_of_injOn Fin.val ?_ ?_
                    · intro x hx
                      simp only [Finset.mem_coe, T1, Finset.mem_filter, Finset.mem_univ, true_and] at hx
                      exact Finset.mem_coe.mpr (Finset.mem_Ico.mpr ⟨hx, x.isLt⟩)
                    · intro x₁ _ x₂ _ h; exact Fin.ext h
                _ = 2 * N - K_cert * m := Nat.card_Ico _ _
            omega
          have hT2 : T2.card ≤ K_cert := by
            have : T2.card ≤ 2 * N - K_cert * m := by
              calc T2.card ≤ (Finset.Ico (K_cert * m) (2 * N)).card := by
                    refine Finset.card_le_card_of_injOn (fun x => ((x.val : ℤ) - k).toNat) ?_ ?_
                    · intro x hx
                      simp only [Finset.mem_coe, T2, Finset.mem_filter, Finset.mem_univ, true_and] at hx
                      exact Finset.mem_coe.mpr (Finset.mem_Ico.mpr ⟨by dsimp only; omega, by dsimp only; omega⟩)
                    · intro x₁ hx₁ x₂ hx₂ h
                      simp only [Finset.mem_coe, T2, Finset.mem_filter, Finset.mem_univ, true_and] at hx₁ hx₂
                      dsimp only at h
                      apply Fin.ext; omega
                _ = 2 * N - K_cert * m := Nat.card_Ico _ _
            omega
          push_cast; linarith [show (T1.card : ℝ) ≤ K_cert from by exact_mod_cast hT1,
                               show (T2.card : ℝ) ≤ K_cert from by exact_mod_cast hT2]
  have hmain :
      ∑ x ∈ Finset.univ.filter isMain,
        (if h : 0 ≤ (x.val : ℤ) - k ∧ (x.val : ℤ) - k < 2 * N
         then prof N x * (1 - prof N ⟨((x.val : ℤ) - k).toNat, by omega⟩) else 0)
      ≤ erdos_36.variants.upper.answer * (N : ℝ) := by
    set s : ℤ := k / (m : ℤ)
    set r : ℕ := (k % (m : ℤ)).toNat
    have hm_int : (0 : ℤ) < (m : ℤ) := by omega
    have hr_lt : r < m := by
      have h1 := Int.emod_nonneg k (ne_of_gt hm_int)
      have h2 := Int.emod_lt_of_pos k hm_int
      omega
    have hk_eq : k = s * (m : ℤ) + (r : ℤ) := by
      have h1 := Int.emod_nonneg k (ne_of_gt hm_int)
      have h2 : (m : ℤ) * s + k % (m : ℤ) = k := Int.mul_ediv_add_emod k (m : ℤ)
      have hr_eq : (r : ℤ) = k % (m : ℤ) := Int.toNat_of_nonneg h1
      linarith
    have hrew :
        ∑ x ∈ Finset.univ.filter isMain,
          (if h : 0 ≤ (x.val : ℤ) - k ∧ (x.val : ℤ) - k < 2 * N
           then prof N x * (1 - prof N ⟨((x.val : ℤ) - k).toNat, by omega⟩) else 0)
        = ∑ u ∈ Finset.range m, ∑ i ∈ Finset.range K_cert,
            (if r ≤ u then
              (if 0 ≤ (i : ℤ) - s ∧ (i : ℤ) - s < K_cert
               then pBin i * (1 - pBin ((i : ℤ) - s).toNat) else 0)
             else
              (if 0 ≤ (i : ℤ) - (s + 1) ∧ (i : ℤ) - (s + 1) < K_cert
               then pBin i * (1 - pBin ((i : ℤ) - (s + 1)).toNat) else 0)) := by
      have hleft :
          ∑ x ∈ Finset.univ.filter isMain,
            (if h : 0 ≤ (x.val : ℤ) - k ∧ (x.val : ℤ) - k < 2 * N
             then prof N x * (1 - prof N ⟨((x.val : ℤ) - k).toNat, by omega⟩) else 0)
          = ∑ x ∈ Finset.univ.filter (fun x : Fin (2 * N) => x.val < K_cert * m),
              if 0 ≤ (x.val : ℤ) - k ∧ (x.val : ℤ) - k < K_cert * m then
                pBin (x.val / m) * (1 - pBin (((x.val : ℤ) - k).toNat / m))
              else 0 := by
        rw [← Finset.sum_filter]
        have hf : (Finset.univ.filter (fun x : Fin (2 * N) => x.val < K_cert * m)).filter
            (fun x => 0 ≤ (x.val : ℤ) - k ∧ (x.val : ℤ) - k < K_cert * m) =
            Finset.univ.filter isMain := by
          ext x; simp [isMain]
        rw [hf]
        refine Finset.sum_congr rfl fun x hx => ?_
        have hm' : isMain x := (Finset.mem_filter.mp hx).2
        have hcond : 0 ≤ (x.val : ℤ) - k ∧ (x.val : ℤ) - k < 2 * N := ⟨hm'.2.1, by omega⟩
        have hy : ((x.val : ℤ) - k).toNat < K_cert * m := by omega
        rw [dif_pos hcond]
        unfold prof
        change (if x.val < K_cert * m then pBin (x.val / m) else (1 : ℝ) / 2) *
          (1 - if ((x.val : ℤ) - k).toNat < K_cert * m then pBin (((x.val : ℤ) - k).toNat / m) else (1 : ℝ) / 2) = _
        rw [if_pos hm'.1, if_pos hy]
      rw [hleft, ← Finset.sum_product']
      refine Finset.sum_bij (fun x _ => (x.val % m, x.val / m)) ?_ ?_ ?_ ?_
      · intro x hx
        have hlt := (Finset.mem_filter.mp hx).2
        simp only [Finset.mem_product, Finset.mem_range]
        exact ⟨Nat.mod_lt _ hm_pos, Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm m K_cert]; exact hlt)⟩
      · intro x₁ _ x₂ _ h
        simp only [Prod.mk.injEq] at h
        apply Fin.ext
        have e1 := Nat.div_add_mod x₁.val m
        have e2 := Nat.div_add_mod x₂.val m
        rw [← e1, ← e2, h.1, h.2]
      · intro ⟨u, i⟩ hq
        simp only [Finset.mem_product, Finset.mem_range] at hq
        have hval : i * m + u < K_cert * m := by
          have : i + 1 ≤ K_cert := hq.2; nlinarith
        refine ⟨⟨i * m + u, lt_of_lt_of_le hval hKm_le⟩, by simp [hval], ?_⟩
        ext
        · simp only
          rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hq.1]
        · simp only
          rw [Nat.add_comm, Nat.add_mul_div_right _ _ hm_pos, Nat.div_eq_of_lt hq.1, zero_add]
      · intro x hx
        have hlt := (Finset.mem_filter.mp hx).2
        set i := x.val / m
        set u := x.val % m
        have hx_eq : x.val = i * m + u := by
          have := Nat.div_add_mod x.val m
          rw [Nat.mul_comm] at this
          exact this.symm
        have hu_lt : u < m := Nat.mod_lt _ hm_pos
        by_cases hru : r ≤ u
        · have hy_eq : (x.val : ℤ) - k = ((i : ℤ) - s) * (m : ℤ) + ((u - r : ℕ) : ℤ) := by
            have h1 : (x.val : ℤ) = (i : ℤ) * (m : ℤ) + (u : ℤ) := by exact_mod_cast hx_eq
            have h2 : ((u - r : ℕ) : ℤ) = (u : ℤ) - (r : ℤ) := Nat.cast_sub hru
            linarith
          by_cases hcond : 0 ≤ (i : ℤ) - s ∧ (i : ℤ) - s < K_cert
          · have h1 : 0 ≤ (x.val : ℤ) - k ∧ (x.val : ℤ) - k < K_cert * m := by
              constructor
              · nlinarith
              · have : (i : ℤ) - s + 1 ≤ K_cert := by omega
                nlinarith
            have hdiv : ((x.val : ℤ) - k).toNat / m = ((i : ℤ) - s).toNat := by
              have hnat : ((x.val : ℤ) - k).toNat = ((i : ℤ) - s).toNat * m + (u - r) := by
                have hz : ((((x.val : ℤ) - k).toNat : ℕ) : ℤ) =
                    ((((i : ℤ) - s).toNat * m + (u - r) : ℕ) : ℤ) := by
                  push_cast
                  rw [Int.toNat_of_nonneg h1.1, Int.toNat_of_nonneg hcond.1]
                  exact hy_eq
                exact_mod_cast hz
              rw [hnat, Nat.add_comm, Nat.add_mul_div_right _ _ hm_pos,
                  Nat.div_eq_of_lt (by omega), zero_add]
            dsimp only
            rw [if_pos h1, if_pos hru, if_pos hcond, hdiv]
          · have h1 : ¬ (0 ≤ (x.val : ℤ) - k ∧ (x.val : ℤ) - k < K_cert * m) := by
              rintro ⟨ha, hb⟩
              apply hcond
              constructor <;> nlinarith
            dsimp only
            rw [if_neg h1, if_pos hru, if_neg hcond]
        · have hy_eq : (x.val : ℤ) - k = ((i : ℤ) - (s + 1)) * (m : ℤ) + ((m + u - r : ℕ) : ℤ) := by
            have h1 : (x.val : ℤ) = (i : ℤ) * (m : ℤ) + (u : ℤ) := by exact_mod_cast hx_eq
            have h2 : ((m + u - r : ℕ) : ℤ) = (m : ℤ) + (u : ℤ) - (r : ℤ) := by
              rw [Nat.cast_sub (by omega), Nat.cast_add]
            linarith
          by_cases hcond : 0 ≤ (i : ℤ) - (s + 1) ∧ (i : ℤ) - (s + 1) < K_cert
          · have h1 : 0 ≤ (x.val : ℤ) - k ∧ (x.val : ℤ) - k < K_cert * m := by
              constructor
              · nlinarith
              · have : (i : ℤ) - (s + 1) + 1 ≤ K_cert := by omega
                nlinarith
            have hdiv : ((x.val : ℤ) - k).toNat / m = ((i : ℤ) - (s + 1)).toNat := by
              have hnat : ((x.val : ℤ) - k).toNat = ((i : ℤ) - (s + 1)).toNat * m + (m + u - r) := by
                have hz : ((((x.val : ℤ) - k).toNat : ℕ) : ℤ) =
                    ((((i : ℤ) - (s + 1)).toNat * m + (m + u - r) : ℕ) : ℤ) := by
                  push_cast
                  rw [Int.toNat_of_nonneg h1.1, Int.toNat_of_nonneg hcond.1]
                  exact hy_eq
                exact_mod_cast hz
              rw [hnat, Nat.add_comm, Nat.add_mul_div_right _ _ hm_pos,
                  Nat.div_eq_of_lt (by omega), zero_add]
            dsimp only
            rw [if_pos h1, if_neg hru, if_pos hcond, hdiv]
          · have h1 : ¬ (0 ≤ (x.val : ℤ) - k ∧ (x.val : ℤ) - k < K_cert * m) := by
              rintro ⟨ha, hb⟩
              apply hcond
              constructor <;> nlinarith
            dsimp only
            rw [if_neg h1, if_neg hru, if_neg hcond]
    rw [hrew]
    have hinner : ∀ u ∈ Finset.range m,
        ∑ i ∈ Finset.range K_cert,
          (if r ≤ u then
            (if 0 ≤ (i : ℤ) - s ∧ (i : ℤ) - s < K_cert
             then pBin i * (1 - pBin ((i : ℤ) - s).toNat) else 0)
           else
            (if 0 ≤ (i : ℤ) - (s + 1) ∧ (i : ℤ) - (s + 1) < K_cert
             then pBin i * (1 - pBin ((i : ℤ) - (s + 1)).toNat) else 0))
        ≤ (B_cert : ℝ) / ((D_cert : ℝ) ^ 2) := by
      intro u _
      by_cases hru : r ≤ u
      · simpa [hru] using shift_bin_sum_le s
      · simpa [hru] using shift_bin_sum_le (s + 1)
    calc _ ≤ ∑ _u ∈ Finset.range m, (B_cert : ℝ) / ((D_cert : ℝ) ^ 2) := Finset.sum_le_sum hinner
      _ = (m : ℝ) * ((B_cert : ℝ) / ((D_cert : ℝ) ^ 2)) := by simp
      _ ≤ erdos_36.variants.upper.answer * (N : ℝ) := by
          have hm_le : (K_cert : ℝ) * (m : ℝ) ≤ 2 * (N : ℝ) := by exact_mod_cast hKm_le
          have hCeq : erdos_36.variants.upper.answer =
              2 * (B_cert : ℝ) / ((K_cert : ℝ) * (D_cert : ℝ) ^ 2) := by
            norm_num [erdos_36.variants.upper.answer, B_cert, K_cert, D_cert]
          rw [hCeq]
          have hKpos : (0 : ℝ) < K_cert := by norm_num [K_cert]
          have hDpos : (0 : ℝ) < (D_cert : ℝ) ^ 2 := by norm_num [D_cert]
          have hKne : (K_cert : ℝ) ≠ 0 := by norm_num [K_cert]
          have hDne : (D_cert : ℝ) ≠ 0 := by norm_num [D_cert]
          have hBnn : (0 : ℝ) ≤ B_cert := by norm_num [B_cert]
          have hmul : (m : ℝ) * ((B_cert : ℝ) / (D_cert : ℝ) ^ 2) * ((K_cert : ℝ) * (D_cert : ℝ) ^ 2)
              = (K_cert : ℝ) * (m : ℝ) * (B_cert : ℝ) := by field_simp
          have hmul2 : (2 * (B_cert : ℝ) / ((K_cert : ℝ) * (D_cert : ℝ) ^ 2)) * (N : ℝ) *
              ((K_cert : ℝ) * (D_cert : ℝ) ^ 2) = 2 * (N : ℝ) * (B_cert : ℝ) := by field_simp
          nlinarith [mul_pos hKpos hDpos]
  linarith

/-! ## Section 4: Two-Matching Concentration & Balancing -/

private lemma overlap_symm_diff_step (A B A' B' : Finset ℤ) (k : ℤ)
    (hAB : A ∪ B = A' ∪ B') (hdisj : Disjoint A B) (hdisj' : Disjoint A' B') :
    (Overlap A' B' k : ℤ) ≤ (Overlap A B k : ℤ) + ((A' \ A).card + (A \ A').card : ℕ) := by
  classical
  have hBdiff : B' \ B = A \ A' := by
    ext x
    simp only [Finset.mem_sdiff]
    constructor
    · rintro ⟨hxB', hxB⟩
      have hxU : x ∈ A ∪ B := hAB ▸ Finset.mem_union_right A' hxB'
      have hxA : x ∈ A := (Finset.mem_union.mp hxU).resolve_right hxB
      have hxA' : x ∉ A' := Finset.disjoint_right.mp hdisj' hxB'
      exact ⟨hxA, hxA'⟩
    · rintro ⟨hxA, hxA'⟩
      have hxU : x ∈ A' ∪ B' := hAB.symm ▸ Finset.mem_union_left B hxA
      have hxB' : x ∈ B' := (Finset.mem_union.mp hxU).resolve_left hxA'
      have hxB : x ∉ B := Finset.disjoint_left.mp hdisj hxA
      exact ⟨hxB', hxB⟩
  let S' := (A' ×ˢ B').filter (fun p => p.1 - p.2 = k)
  let S  := (A ×ˢ B).filter (fun p => p.1 - p.2 = k)
  let E1 := (A' \ A).image (fun a => (a, a - k))
  let E2 := (A \ A').image (fun b => (b + k, b))
  have hsub : S' ⊆ S ∪ (E1 ∪ E2) := by
    intro ⟨a, b⟩ hp
    simp only [S', Finset.mem_filter, Finset.mem_product] at hp
    obtain ⟨⟨ha', hb'⟩, hsub_eq⟩ := hp
    by_cases ha : a ∈ A
    · by_cases hb : b ∈ B
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨ha, hb⟩, hsub_eq⟩)
      · apply Finset.mem_union_right; apply Finset.mem_union_right
        have hbAA : b ∈ A \ A' := hBdiff ▸ Finset.mem_sdiff.mpr ⟨hb', hb⟩
        exact Finset.mem_image.mpr ⟨b, hbAA, Prod.ext (by omega) rfl⟩
    · apply Finset.mem_union_right; apply Finset.mem_union_left
      exact Finset.mem_image.mpr ⟨a, Finset.mem_sdiff.mpr ⟨ha', ha⟩, Prod.ext rfl (by omega)⟩
  have hcard : S'.card ≤ S.card + ((A' \ A).card + (A \ A').card) := by
    calc S'.card ≤ (S ∪ (E1 ∪ E2)).card := Finset.card_le_card hsub
      _ ≤ S.card + (E1 ∪ E2).card := Finset.card_union_le _ _
      _ ≤ S.card + (E1.card + E2.card) := Nat.add_le_add_left (Finset.card_union_le _ _) _
      _ ≤ S.card + ((A' \ A).card + (A \ A').card) := by
          gcongr <;> exact Finset.card_image_le
  have hO1 : Overlap A' B' k = S'.card := by simp [Overlap, S', Finset.product_eq_sprod]
  have hO2 : Overlap A B k = S.card := by simp [Overlap, S, Finset.product_eq_sprod]
  have : Overlap A' B' k ≤ Overlap A B k + ((A' \ A).card + (A \ A').card) := by omega
  omega

private lemma exists_balanced_near (N : ℕ) (A₀ : Finset ℤ) (hsub : A₀ ⊆ Finset.Icc (1 : ℤ) (2 * N)) :
    ∃ A : Finset ℤ, A ⊆ Finset.Icc (1 : ℤ) (2 * N) ∧ A.card = N ∧
      ((A \ A₀).card + (A₀ \ A).card : ℤ) = |(A₀.card : ℤ) - N| := by
  classical
  set U := Finset.Icc (1 : ℤ) (2 * N)
  have hUcard : U.card = 2 * N := by simp [U, Int.card_Icc]; omega
  by_cases hle : N ≤ A₀.card
  · obtain ⟨A, hAA₀, hAcard⟩ := Finset.exists_subset_card_eq hle
    refine ⟨A, hAA₀.trans hsub, hAcard, ?_⟩
    have h1 : (A \ A₀).card = 0 := by simp [Finset.sdiff_eq_empty_iff_subset.mpr hAA₀]
    have h2 : (A₀ \ A).card = A₀.card - N := by
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hAA₀, hAcard]
    rw [h1, h2, abs_of_nonneg (by omega)]; omega
  · have hlt : A₀.card ≤ N := le_of_not_ge hle
    have hrem : N - A₀.card ≤ (U \ A₀).card := by
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hsub, hUcard]; omega
    obtain ⟨E, hEU, hEcard⟩ := Finset.exists_subset_card_eq hrem
    have hdisj : Disjoint A₀ E := Finset.disjoint_of_subset_right hEU Finset.disjoint_sdiff
    refine ⟨A₀ ∪ E, Finset.union_subset hsub (hEU.trans Finset.sdiff_subset), ?_, ?_⟩
    · rw [Finset.card_union_of_disjoint hdisj, hEcard]; omega
    · have h1 : ((A₀ ∪ E) \ A₀).card = E.card := by
        rw [Finset.union_sdiff_cancel_left hdisj]
      have h2 : (A₀ \ (A₀ ∪ E)).card = 0 := by
        simp [Finset.sdiff_eq_empty_iff_subset.mpr Finset.subset_union_left]
      rw [h1, h2, hEcard, abs_of_nonpos (by omega)]; omega

private def toInt (N : ℕ) (x : Fin (2 * N)) : ℤ := (x.val : ℤ) + 1

private def setA (N : ℕ) (ω : Fin (2 * N) → Bool) : Finset ℤ :=
  (Finset.univ.filter (fun x : Fin (2 * N) => ω x = true)).image (toInt N)

private noncomputable def Z0 (N : ℕ) (x : Fin (2 * N)) (ω : Fin (2 * N) → Bool) : ℝ :=
  (if ω x then (1 : ℝ) else 0) - prof N x

private def shifts (N : ℕ) : Finset ℤ :=
  (Finset.Icc (-(2 * (N : ℤ) - 1)) (2 * (N : ℤ) - 1)).filter (· ≠ 0)

private def matchIdx (N : ℕ) (k : ℤ) (par : Bool) : Finset (Fin (2 * N)) :=
  Finset.univ.filter (fun x : Fin (2 * N) =>
    0 ≤ (x.val : ℤ) - k ∧ (x.val : ℤ) - k < 2 * N ∧ ((x.val / k.natAbs) % 2 == if par then 1 else 0))

private noncomputable def edgeZ (N : ℕ) (k : ℤ) (x : Fin (2 * N)) (ω : Fin (2 * N) → Bool) : ℝ :=
  if h : 0 ≤ (x.val : ℤ) - k ∧ (x.val : ℤ) - k < 2 * N then
    let y : Fin (2 * N) := ⟨((x.val : ℤ) - k).toNat, by omega⟩
    (if ω x then (1 : ℝ) else 0) * (if !ω y then (1 : ℝ) else 0) - prof N x * (1 - prof N y)
  else 0

private lemma prob_bad0_le (N : ℕ) (δ : ℝ) (hδ : 0 < δ) (hNpos : (0 : ℝ) < (N : ℝ)) :
    ∑ ω ∈ Finset.univ.filter (fun ω => δ * (N : ℝ) < |∑ x : Fin (2 * N), Z0 N x ω|), pmf (prof N) ω
      ≤ 12 / (δ ^ 4 * (N : ℝ) ^ 2) := by
  classical
  have hp := prof_bounds N
  have h4 : expect (prof N) (fun ω => (∑ x : Fin (2 * N), Z0 N x ω) ^ 4) ≤ 12 * (N : ℝ) ^ 2 := by
    have h := expect_sum_pow_four_le (prof N) hp Finset.univ (fun x => {x}) (Z0 N)
      (fun i _ j _ hij => Finset.disjoint_singleton.mpr hij)
      (fun i _ ω₁ ω₂ h => by simp [Z0, h i (Finset.mem_singleton_self i)])
      (fun i _ => by
        have hfun : Z0 N i = fun ω => (if ω i then (1 : ℝ) else 0) - prof N i := rfl
        rw [hfun, expect_sub, expect_ind_single, expect_const, sub_self])
      (fun i _ ω => by
        have hb := hp i
        dsimp only [Z0]
        cases hω : ω i <;> simp <;> rw [abs_le] <;> constructor <;> linarith)
    simp only [Finset.card_univ, Fintype.card_fin] at h
    push_cast at h; linarith
  have hm := markov_fourth hp (fun ω => ∑ x : Fin (2 * N), Z0 N x ω) (mul_pos hδ hNpos) h4
  refine hm.trans_eq ?_
  have hδne : δ ≠ 0 := ne_of_gt hδ
  have hNne : (N : ℝ) ≠ 0 := ne_of_gt hNpos
  field_simp

private lemma prob_badShift_le (N : ℕ) (δ : ℝ) (hδ : 0 < δ) (hNpos : (0 : ℝ) < (N : ℝ))
    (k : ℤ) (hk0 : k ≠ 0) (par : Bool) :
    ∑ ω ∈ Finset.univ.filter (fun ω => δ * (N : ℝ) < |∑ x ∈ matchIdx N k par, edgeZ N k x ω|), pmf (prof N) ω
      ≤ 12 / (δ ^ 4 * (N : ℝ) ^ 2) := by
  classical
  have hp := prof_bounds N
  have hd_pos : 0 < k.natAbs := Int.natAbs_pos.mpr hk0
  let supp (x : Fin (2 * N)) : Finset (Fin (2 * N)) :=
    if h : 0 ≤ (x.val : ℤ) - k ∧ (x.val : ℤ) - k < 2 * N then
      {x, ⟨((x.val : ℤ) - k).toNat, by omega⟩}
    else ∅
  have h4 : expect (prof N) (fun ω => (∑ x ∈ matchIdx N k par, edgeZ N k x ω) ^ 4) ≤ 12 * (N : ℝ) ^ 2 := by
    have h := expect_sum_pow_four_le (prof N) hp (matchIdx N k par) supp (edgeZ N k)
      (by
        intro x₁ hx₁ x₂ hx₂ hne
        simp only [matchIdx, Finset.mem_filter, Finset.mem_univ, true_and] at hx₁ hx₂
        have h1 : 0 ≤ (x₁.val : ℤ) - k ∧ (x₁.val : ℤ) - k < 2 * N := ⟨hx₁.1, hx₁.2.1⟩
        have h2 : 0 ≤ (x₂.val : ℤ) - k ∧ (x₂.val : ℤ) - k < 2 * N := ⟨hx₂.1, hx₂.2.1⟩
        dsimp only [supp]
        rw [dif_pos h1, dif_pos h2, Finset.disjoint_left]
        intro z hz₁ hz₂
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz₁ hz₂
        have hpar1 : x₁.val / k.natAbs % 2 = if par then 1 else 0 := beq_iff_eq.mp hx₁.2.2
        have hpar2 : x₂.val / k.natAbs % 2 = if par then 1 else 0 := beq_iff_eq.mp hx₂.2.2
        have hneq_val : x₁.val ≠ x₂.val := fun hv => hne (Fin.ext hv)
        have hstep : ∀ a b : ℕ, (b : ℤ) = (a : ℤ) - k → a / k.natAbs % 2 ≠ b / k.natAbs % 2 := by
          intro a b hab
          by_cases hks : 0 ≤ k
          · have ha : a = b + k.natAbs := by omega
            rw [ha, Nat.add_div_right _ hd_pos]; omega
          · have hb : b = a + k.natAbs := by omega
            rw [hb, Nat.add_div_right _ hd_pos]; omega
        rcases hz₁ with h1z | h1z <;> rcases hz₂ with h2z | h2z
        · exact hne (h1z.symm.trans h2z)
        · have hv : x₁.val = ((x₂.val : ℤ) - k).toNat := congrArg Fin.val (h1z.symm.trans h2z)
          exact hstep x₂.val x₁.val (by omega) (by rw [hpar2, hpar1])
        · have hv : ((x₁.val : ℤ) - k).toNat = x₂.val := congrArg Fin.val (h1z.symm.trans h2z)
          exact hstep x₁.val x₂.val (by omega) (by rw [hpar1, hpar2])
        · have hv : ((x₁.val : ℤ) - k).toNat = ((x₂.val : ℤ) - k).toNat := congrArg Fin.val (h1z.symm.trans h2z)
          exact hneq_val (by omega))
      (by
        intro x hx ω₁ ω₂ h
        simp only [matchIdx, Finset.mem_filter, Finset.mem_univ, true_and] at hx
        have h1 : 0 ≤ (x.val : ℤ) - k ∧ (x.val : ℤ) - k < 2 * N := ⟨hx.1, hx.2.1⟩
        dsimp only [edgeZ]
        rw [dif_pos h1, dif_pos h1]
        have hsupp : supp x = {x, ⟨((x.val : ℤ) - k).toNat, by omega⟩} := by
          dsimp only [supp]; rw [dif_pos h1]
        rw [hsupp] at h
        rw [h x (by simp), h ⟨((x.val : ℤ) - k).toNat, by omega⟩ (by simp)])
      (by
        intro x hx
        simp only [matchIdx, Finset.mem_filter, Finset.mem_univ, true_and] at hx
        have h1 : 0 ≤ (x.val : ℤ) - k ∧ (x.val : ℤ) - k < 2 * N := ⟨hx.1, hx.2.1⟩
        have hfun : edgeZ N k x = fun ω =>
            (if ω x then (1 : ℝ) else 0) * (if !ω ⟨((x.val : ℤ) - k).toNat, by omega⟩ then (1 : ℝ) else 0) -
            prof N x * (1 - prof N ⟨((x.val : ℤ) - k).toNat, by omega⟩) := by
          funext ω; dsimp only [edgeZ]; rw [dif_pos h1]
        rw [hfun]
        have hxy : x ≠ ⟨((x.val : ℤ) - k).toNat, by omega⟩ := by
          intro hEq; have hv : x.val = ((x.val : ℤ) - k).toNat := congrArg Fin.val hEq; omega
        rw [expect_sub, expect_ind_pair (prof N) hxy, expect_const, sub_self])
      (by
        intro x hx ω
        simp only [matchIdx, Finset.mem_filter, Finset.mem_univ, true_and] at hx
        have h1 : 0 ≤ (x.val : ℤ) - k ∧ (x.val : ℤ) - k < 2 * N := ⟨hx.1, hx.2.1⟩
        dsimp only [edgeZ]; rw [dif_pos h1]
        set y : Fin (2 * N) := ⟨((x.val : ℤ) - k).toNat, by omega⟩
        have hpx := hp x; have hpy := hp y
        have hprod0 : 0 ≤ prof N x * (1 - prof N y) := mul_nonneg hpx.1 (by linarith)
        have hprod1 : prof N x * (1 - prof N y) ≤ 1 := by nlinarith
        rw [abs_le]
        cases hwx : ω x <;> cases hwy : ω y <;> simp <;> constructor <;> linarith)
    have hcard_le : ((matchIdx N k par).card : ℝ) ≤ 2 * (N : ℝ) := by
      have : (matchIdx N k par).card ≤ (Finset.univ : Finset (Fin (2 * N))).card :=
        Finset.card_le_univ _
      simp only [Finset.card_univ, Fintype.card_fin] at this
      exact_mod_cast this
    calc expect (prof N) (fun ω => (∑ x ∈ matchIdx N k par, edgeZ N k x ω) ^ 4)
        ≤ 3 * ((matchIdx N k par).card : ℝ) ^ 2 := h
      _ ≤ 3 * (2 * (N : ℝ)) ^ 2 := by nlinarith
      _ = 12 * (N : ℝ) ^ 2 := by ring
  have hm := markov_fourth hp (fun ω => ∑ x ∈ matchIdx N k par, edgeZ N k x ω) (mul_pos hδ hNpos) h4
  refine hm.trans_eq ?_
  have hδne : δ ≠ 0 := ne_of_gt hδ
  have hNne : (N : ℝ) ≠ 0 := ne_of_gt hNpos
  field_simp

private lemma setA_subset_Icc (N : ℕ) (ω : Fin (2 * N) → Bool) :
    setA N ω ⊆ Finset.Icc (1 : ℤ) (2 * N) := by
  intro z hz
  obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hz
  simp only [Finset.mem_Icc, toInt]; omega

private lemma overlap_setA_eq (N : ℕ) (ω₀ : Fin (2 * N) → Bool) (k : ℤ) :
    (Overlap (setA N ω₀) (Finset.Icc (1 : ℤ) (2 * N) \ setA N ω₀) k : ℝ) =
      ∑ x : Fin (2 * N),
        if h : 0 ≤ (x.val : ℤ) - k ∧ (x.val : ℤ) - k < 2 * N then
          (if ω₀ x then (1 : ℝ) else 0) * (if !ω₀ ⟨((x.val : ℤ) - k).toNat, by omega⟩ then (1 : ℝ) else 0)
        else 0 := by
  classical
  have hA₀sub := setA_subset_Icc N ω₀
  have hcard_eq : Overlap (setA N ω₀) (Finset.Icc (1 : ℤ) (2 * N) \ setA N ω₀) k =
      (Finset.univ.filter (fun x : Fin (2 * N) =>
        ∃ h : 0 ≤ (x.val : ℤ) - k ∧ (x.val : ℤ) - k < 2 * N,
          ω₀ x = true ∧ ω₀ ⟨((x.val : ℤ) - k).toNat, by omega⟩ = false)).card := by
    unfold Overlap
    rw [Finset.product_eq_sprod]
    refine Finset.card_bij (fun p hp => ⟨(p.1 - 1).toNat, by
      obtain ⟨hab, _⟩ := Finset.mem_filter.mp hp
      have haU := hA₀sub (Finset.mem_product.mp hab).1
      simp only [Finset.mem_Icc] at haU; omega⟩) ?_ ?_ ?_
    · rintro ⟨a, b⟩ hp
      obtain ⟨hab, hsub_eq⟩ := Finset.mem_filter.mp hp
      obtain ⟨haA, hbB⟩ := Finset.mem_product.mp hab
      obtain ⟨xa, hxa, rfl⟩ := Finset.mem_image.mp haA
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hxa
      have hbU : b ∈ Finset.Icc (1 : ℤ) (2 * N) := (Finset.mem_sdiff.mp hbB).1
      have hbNA : b ∉ setA N ω₀ := (Finset.mem_sdiff.mp hbB).2
      simp only [Finset.mem_Icc, toInt] at hbU hsub_eq ⊢
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have hval : ((xa.val : ℤ) + 1 - 1).toNat = xa.val := by omega
      refine ⟨by omega, ?_, ?_⟩
      · simpa [Fin.ext_iff, hval] using hxa
      · set yb : Fin (2 * N) := ⟨((((xa.val : ℤ) + 1 - 1).toNat : ℤ) - k).toNat, by omega⟩
        have hyb_int : toInt N yb = b := by simp [toInt, yb]; omega
        cases hwy : ω₀ yb
        · rfl
        · exfalso; apply hbNA
          exact Finset.mem_image.mpr ⟨yb, by simp [hwy], hyb_int⟩
    · rintro ⟨a₁, b₁⟩ hp₁ ⟨a₂, b₂⟩ hp₂ hEq
      obtain ⟨hab₁, hs₁⟩ := Finset.mem_filter.mp hp₁
      obtain ⟨hab₂, hs₂⟩ := Finset.mem_filter.mp hp₂
      have ha₁ := hA₀sub (Finset.mem_product.mp hab₁).1
      have ha₂ := hA₀sub (Finset.mem_product.mp hab₂).1
      simp only [Finset.mem_Icc] at ha₁ ha₂
      have hv : (a₁ - 1).toNat = (a₂ - 1).toNat := congrArg Fin.val hEq
      exact Prod.ext (by omega) (by omega)
    · intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
      obtain ⟨hcond, hwx, hwy⟩ := hx
      set y : Fin (2 * N) := ⟨((x.val : ℤ) - k).toNat, by omega⟩
      refine ⟨(toInt N x, toInt N y), ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_product]
        refine ⟨⟨?_, ?_⟩, ?_⟩
        · exact Finset.mem_image.mpr ⟨x, by simp [hwx], rfl⟩
        · apply Finset.mem_sdiff.mpr
          refine ⟨by simp [toInt]; omega, ?_⟩
          intro hmem
          obtain ⟨z, hz, hzeq⟩ := Finset.mem_image.mp hmem
          have hzy : z = y := Fin.ext (by simp [toInt] at hzeq; omega)
          subst hzy
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz
          rw [hwy] at hz; exact Bool.false_ne_true hz
        · simp [toInt, y]; omega
      · apply Fin.ext; simp [toInt]
  rw [hcard_eq, Finset.card_filter]
  push_cast
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases hcond : 0 ≤ (x.val : ℤ) - k ∧ (x.val : ℤ) - k < 2 * N
  · rw [dif_pos hcond]
    have h1 : (∃ h : 0 ≤ (x.val : ℤ) - k ∧ (x.val : ℤ) - k < 2 * N,
        ω₀ x = true ∧ ω₀ ⟨((x.val : ℤ) - k).toNat, by omega⟩ = false) ↔
        (ω₀ x = true ∧ ω₀ ⟨((x.val : ℤ) - k).toNat, by omega⟩ = false) :=
      ⟨fun ⟨_, h⟩ => h, fun h => ⟨hcond, h⟩⟩
    rw [if_congr h1 rfl rfl]
    cases ω₀ x <;> cases ω₀ ⟨((x.val : ℤ) - k).toNat, by omega⟩ <;> simp
  · rw [dif_neg hcond, if_neg (fun ⟨hh, _⟩ => hcond hh)]

private lemma exists_good_omega (N : ℕ) (δ : ℝ) (hδ : 0 < δ)
    (hN1 : K_cert ≤ 2 * N) (hN2 : 108 / δ ^ 4 < (N : ℝ)) :
    ∃ ω₀ : Fin (2 * N) → Bool,
      |∑ x : Fin (2 * N), Z0 N x ω₀| ≤ δ * (N : ℝ) ∧
      ∀ k ∈ shifts N, ∀ par : Bool, |∑ x ∈ matchIdx N k par, edgeZ N k x ω₀| ≤ δ * (N : ℝ) := by
  classical
  have hδ4pos : 0 < δ ^ 4 := pow_pos hδ 4
  have hNpos : (0 : ℝ) < (N : ℝ) := by
    have h108 : 0 < 108 / δ ^ 4 := div_pos (by norm_num) hδ4pos
    linarith
  have hp := prof_bounds N
  let bad0 : Finset (Fin (2 * N) → Bool) :=
    Finset.univ.filter (fun ω => δ * (N : ℝ) < |∑ x : Fin (2 * N), Z0 N x ω|)
  let badShift (k : ℤ) (par : Bool) : Finset (Fin (2 * N) → Bool) :=
    Finset.univ.filter (fun ω => δ * (N : ℝ) < |∑ x ∈ matchIdx N k par, edgeZ N k x ω|)
  let allBad : Finset (Fin (2 * N) → Bool) :=
    bad0 ∪ ((shifts N).biUnion (fun k => badShift k false ∪ badShift k true))
  have hallBad_lt : ∑ ω ∈ allBad, pmf (prof N) ω < 1 := by
    have hsum_ub : ∀ A B : Finset (Fin (2 * N) → Bool),
        ∑ ω ∈ A ∪ B, pmf (prof N) ω ≤ (∑ ω ∈ A, pmf (prof N) ω) + (∑ ω ∈ B, pmf (prof N) ω) := by
      intro A B
      have h1 := Finset.sum_union_inter (s₁ := A) (s₂ := B) (f := pmf (prof N))
      have h2 : 0 ≤ ∑ ω ∈ A ∩ B, pmf (prof N) ω := Finset.sum_nonneg fun ω _ => pmf_nonneg hp ω
      linarith
    have hbiUnion : ∀ (s : Finset ℤ) (f : ℤ → Finset (Fin (2 * N) → Bool)),
        ∑ ω ∈ s.biUnion f, pmf (prof N) ω ≤ ∑ k ∈ s, ∑ ω ∈ f k, pmf (prof N) ω := by
      intro s f
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        rw [Finset.biUnion_insert, Finset.sum_insert ha]
        exact (hsum_ub _ _).trans (add_le_add (le_refl _) ih)
    have hshifts_card : (shifts N).card ≤ 4 * N := by
      have hsub : shifts N ⊆ Finset.Icc (-(2 * (N : ℤ) - 1)) (2 * (N : ℤ) - 1) :=
        Finset.filter_subset _ _
      calc (shifts N).card ≤ (Finset.Icc (-(2 * (N : ℤ) - 1)) (2 * (N : ℤ) - 1)).card :=
            Finset.card_le_card hsub
        _ ≤ 4 * N := by rw [Int.card_Icc]; omega
    have hdenom_pos : 0 < δ ^ 4 * (N : ℝ) ^ 2 := mul_pos hδ4pos (sq_pos_of_pos hNpos)
    have hdenom_nn : 0 ≤ δ ^ 4 * (N : ℝ) ^ 2 := le_of_lt hdenom_pos
    calc ∑ ω ∈ allBad, pmf (prof N) ω
        ≤ (∑ ω ∈ bad0, pmf (prof N) ω) +
          ∑ k ∈ shifts N, ((∑ ω ∈ badShift k false, pmf (prof N) ω) + (∑ ω ∈ badShift k true, pmf (prof N) ω)) := by
            refine (hsum_ub _ _).trans (add_le_add (le_refl _) ?_)
            refine (hbiUnion _ _).trans (Finset.sum_le_sum fun k _ => hsum_ub _ _)
      _ ≤ 12 / (δ ^ 4 * (N : ℝ) ^ 2) +
          ∑ _k ∈ shifts N, (12 / (δ ^ 4 * (N : ℝ) ^ 2) + 12 / (δ ^ 4 * (N : ℝ) ^ 2)) := by
            refine add_le_add (prob_bad0_le N δ hδ hNpos) (Finset.sum_le_sum fun k hk => ?_)
            have hk0 : k ≠ 0 := (Finset.mem_filter.mp hk).2
            exact add_le_add (prob_badShift_le N δ hδ hNpos k hk0 false)
              (prob_badShift_le N δ hδ hNpos k hk0 true)
      _ = (12 + 24 * ((shifts N).card : ℝ)) / (δ ^ 4 * (N : ℝ) ^ 2) := by
            simp [Finset.sum_const]; ring
      _ ≤ (12 + 24 * (4 * (N : ℝ))) / (δ ^ 4 * (N : ℝ) ^ 2) := by
            refine div_le_div_of_nonneg_right ?_ hdenom_nn
            have hs : ((shifts N).card : ℝ) ≤ 4 * (N : ℝ) := by exact_mod_cast hshifts_card
            linarith
      _ ≤ (108 * (N : ℝ)) / (δ ^ 4 * (N : ℝ) ^ 2) := by
            refine div_le_div_of_nonneg_right ?_ hdenom_nn
            have hNge1 : (1 : ℝ) ≤ (N : ℝ) := by
              have : 1 ≤ N := by simp only [K_cert] at hN1; omega
              exact_mod_cast this
            linarith
      _ = (108 / δ ^ 4) / (N : ℝ) := by
            have hδne : δ ≠ 0 := ne_of_gt hδ
            have hNne : (N : ℝ) ≠ 0 := ne_of_gt hNpos
            field_simp
      _ < 1 := (div_lt_one hNpos).mpr hN2
  have hex : ∃ ω₀ : Fin (2 * N) → Bool, ω₀ ∉ allBad := by
    by_contra hno
    push Not at hno
    have hall : allBad = Finset.univ := Finset.eq_univ_iff_forall.mpr hno
    rw [hall, sum_pmf] at hallBad_lt
    exact lt_irrefl 1 hallBad_lt
  obtain ⟨ω₀, hω₀⟩ := hex
  refine ⟨ω₀, ?_, ?_⟩
  · have hnot0 : ω₀ ∉ bad0 := fun h => hω₀ (Finset.mem_union_left _ h)
    have hnot' : ¬ (δ * (N : ℝ) < |∑ x : Fin (2 * N), Z0 N x ω₀|) := by simpa [bad0] using hnot0
    exact le_of_not_gt hnot'
  · intro k hk par
    have hnotS : ω₀ ∉ badShift k par := by
      intro h
      apply hω₀; apply Finset.mem_union_right
      refine Finset.mem_biUnion.mpr ⟨k, hk, ?_⟩
      cases par
      · exact Finset.mem_union_left _ h
      · exact Finset.mem_union_right _ h
    have hnot' : ¬ (δ * (N : ℝ) < |∑ x ∈ matchIdx N k par, edgeZ N k x ω₀|) := by
      simpa [badShift] using hnotS
    exact le_of_not_gt hnot'

private lemma exists_good_partition (N : ℕ) (δ : ℝ) (hδ : 0 < δ)
    (hN1 : K_cert ≤ 2 * N) (hN2 : 108 / δ ^ 4 < (N : ℝ)) :
    (M N : ℝ) ≤ erdos_36.variants.upper.answer * (N : ℝ) + 2 * (K_cert : ℝ) + 3 * δ * (N : ℝ) := by
  classical
  have hNpos : (0 : ℝ) < (N : ℝ) := by
    have h108 : 0 < 108 / δ ^ 4 := div_pos (by norm_num) (pow_pos hδ 4)
    linarith
  have hRHS_nn : 0 ≤ erdos_36.variants.upper.answer * (N : ℝ) + 2 * (K_cert : ℝ) + 3 * δ * (N : ℝ) := by
    have hCnn : 0 ≤ erdos_36.variants.upper.answer := by norm_num [erdos_36.variants.upper.answer]
    have h1 : 0 ≤ erdos_36.variants.upper.answer * (N : ℝ) := mul_nonneg hCnn (le_of_lt hNpos)
    have h2 : 0 ≤ (K_cert : ℝ) := Nat.cast_nonneg _
    have h3 : 0 ≤ δ * (N : ℝ) := mul_nonneg (le_of_lt hδ) (le_of_lt hNpos)
    linarith
  obtain ⟨ω₀, hnot0, hnotS⟩ := exists_good_omega N δ hδ hN1 hN2
  let U : Finset ℤ := Finset.Icc (1 : ℤ) (2 * N)
  let A₀ := setA N ω₀
  let B₀ := U \ A₀
  have hA₀sub : A₀ ⊆ U := setA_subset_Icc N ω₀
  have hA₀card : (A₀.card : ℝ) = ∑ x : Fin (2 * N), if ω₀ x then (1 : ℝ) else 0 := by
    have hinj : Function.Injective (toInt N) := fun x y h => Fin.ext (by simp [toInt] at h; omega)
    dsimp only [A₀, setA]
    rw [Finset.card_image_of_injective _ hinj]
    simp [Finset.sum_boole]
  have hcard_dev : |(A₀.card : ℝ) - (N : ℝ)| ≤ δ * (N : ℝ) := by
    have hsumZ0 : ∑ x : Fin (2 * N), Z0 N x ω₀ = (A₀.card : ℝ) - (N : ℝ) := by
      simp only [Z0, Finset.sum_sub_distrib, ← hA₀card, sum_prof N hN1]
    rwa [hsumZ0] at hnot0
  obtain ⟨A, hAsub, hAcard, hAdiff⟩ := exists_balanced_near N A₀ hA₀sub
  let B := U \ A
  have hdisj : Disjoint A B := Finset.disjoint_sdiff
  have hunion : A ∪ B = U := Finset.union_sdiff_of_subset hAsub
  have hBcard : A.card = B.card := by
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hAsub, hAcard]
    have hU : U.card = 2 * N := by simp [U, Int.card_Icc]; omega
    omega
  have hov_le : ∀ k : ℤ, (Overlap A B k : ℝ) ≤
      erdos_36.variants.upper.answer * (N : ℝ) + 2 * (K_cert : ℝ) + 3 * δ * (N : ℝ) := by
    intro k
    by_cases hk0 : k = 0
    · subst hk0
      have h0 : Overlap A B 0 = 0 := by
        rw [Overlap, Finset.product_eq_sprod, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        rintro ⟨a, b⟩ hab heq
        obtain ⟨ha, hb⟩ := Finset.mem_product.mp hab
        have hEq : a = b := by omega
        exact Finset.disjoint_left.mp hdisj ha (hEq ▸ hb)
      rw [h0]; simp only [Nat.cast_zero]; exact hRHS_nn
    · by_cases hkin : -(2 * (N : ℤ) - 1) ≤ k ∧ k ≤ 2 * (N : ℤ) - 1
      · have hk_mem : k ∈ shifts N := by
          simp only [shifts, Finset.mem_filter, Finset.mem_Icc]
          exact ⟨hkin, hk0⟩
        have hO0_eq := overlap_setA_eq N ω₀ k
        have hsplit_sum :
            (Overlap A₀ B₀ k : ℝ) -
              (∑ x : Fin (2 * N),
                if h : 0 ≤ (x.val : ℤ) - k ∧ (x.val : ℤ) - k < 2 * N
                then prof N x * (1 - prof N ⟨((x.val : ℤ) - k).toNat, by omega⟩) else 0)
            = (∑ x ∈ matchIdx N k false, edgeZ N k x ω₀) + (∑ x ∈ matchIdx N k true, edgeZ N k x ω₀) := by
          dsimp only [A₀, B₀, U]
          rw [hO0_eq, ← Finset.sum_sub_distrib]
          have hsub_eq : ∀ x : Fin (2 * N),
              (if h : 0 ≤ (x.val : ℤ) - k ∧ (x.val : ℤ) - k < 2 * N then
                (if ω₀ x then (1 : ℝ) else 0) * (if !ω₀ ⟨((x.val : ℤ) - k).toNat, by omega⟩ then (1 : ℝ) else 0)
               else 0) -
              (if h : 0 ≤ (x.val : ℤ) - k ∧ (x.val : ℤ) - k < 2 * N then
                prof N x * (1 - prof N ⟨((x.val : ℤ) - k).toNat, by omega⟩)
               else 0) = edgeZ N k x ω₀ := by
            intro x
            by_cases hc : 0 ≤ (x.val : ℤ) - k ∧ (x.val : ℤ) - k < 2 * N
            · simp only [edgeZ, dif_pos hc]
            · simp only [edgeZ, dif_neg hc, sub_zero]
          simp_rw [hsub_eq]
          have hdisjM : Disjoint (matchIdx N k false) (matchIdx N k true) := by
            rw [Finset.disjoint_left]
            intro x h1 h2
            simp only [matchIdx, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
            have a1 : x.val / k.natAbs % 2 = 0 := beq_iff_eq.mp h1.2.2
            have a2 : x.val / k.natAbs % 2 = 1 := beq_iff_eq.mp h2.2.2
            omega
          rw [← Finset.sum_union hdisjM]
          symm
          refine Finset.sum_subset (Finset.subset_univ _) fun x _ hnot => ?_
          by_cases hc : 0 ≤ (x.val : ℤ) - k ∧ (x.val : ℤ) - k < 2 * N
          · exfalso; apply hnot
            by_cases hp2 : x.val / k.natAbs % 2 = 0
            · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc.1, hc.2, beq_iff_eq.mpr hp2⟩)
            · have hp1 : x.val / k.natAbs % 2 = 1 := by omega
              exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc.1, hc.2, beq_iff_eq.mpr hp1⟩)
          · simp only [edgeZ, dif_neg hc]
        have hmF : ∑ x ∈ matchIdx N k false, edgeZ N k x ω₀ ≤ δ * (N : ℝ) :=
          (le_abs_self _).trans (hnotS k hk_mem false)
        have hmT : ∑ x ∈ matchIdx N k true, edgeZ N k x ω₀ ≤ δ * (N : ℝ) :=
          (le_abs_self _).trans (hnotS k hk_mem true)
        have hE := expected_overlap_le N hN1 k
        have hstep := overlap_symm_diff_step A₀ B₀ A B k (by rw [hunion, Finset.union_sdiff_of_subset hA₀sub])
          Finset.disjoint_sdiff hdisj
        have hdiff_real : (((A \ A₀).card + (A₀ \ A).card : ℕ) : ℝ) ≤ δ * (N : ℝ) := by
          have h1 : (((A \ A₀).card + (A₀ \ A).card : ℕ) : ℤ) = |(A₀.card : ℤ) - N| := hAdiff
          have h2 : (((A \ A₀).card + (A₀ \ A).card : ℕ) : ℝ) = |(A₀.card : ℝ) - (N : ℝ)| := by
            exact_mod_cast h1
          linarith
        have hstep_r : (Overlap A B k : ℝ) ≤ (Overlap A₀ B₀ k : ℝ) +
            (((A \ A₀).card + (A₀ \ A).card : ℕ) : ℝ) := by
          exact_mod_cast hstep
        linarith
      · have h0 : Overlap A B k = 0 := by
          rw [Overlap, Finset.product_eq_sprod, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          rintro ⟨a, b⟩ hab heq
          obtain ⟨ha, hb⟩ := Finset.mem_product.mp hab
          have haU : a ∈ U := hAsub ha
          have hbU : b ∈ U := (Finset.mem_sdiff.mp hb).1
          simp only [U, Finset.mem_Icc] at haU hbU
          omega
        rw [h0]; simp only [Nat.cast_zero]; exact hRHS_nn
  have hM_le : M N ≤ MaxOverlap A B :=
    Nat.sInf_le ⟨A, B, hdisj, hunion, hBcard, rfl⟩
  have hMax_le : (MaxOverlap A B : ℝ) ≤
      erdos_36.variants.upper.answer * (N : ℝ) + 2 * (K_cert : ℝ) + 3 * δ * (N : ℝ) := by
    have hnat_bound : MaxOverlap A B ≤ Nat.floor (erdos_36.variants.upper.answer * (N : ℝ) +
        2 * (K_cert : ℝ) + 3 * δ * (N : ℝ)) := by
      refine ciSup_le fun k => ?_
      exact Nat.le_floor (hov_le k)
    exact (Nat.cast_le.mpr hnat_bound).trans (Nat.floor_le hRHS_nn)
  exact (Nat.cast_le.mpr hM_le).trans hMax_le

/-! ## Section 5: Main Theorem (`Erdos36.erdos_36.variants.upper`) -/

private lemma M_le_self (N : ℕ) : M N ≤ N := by
  let A : Finset ℤ := Finset.Icc 1 N
  let B : Finset ℤ := Finset.Icc (N + 1) (2 * N)
  have hdisj : Disjoint A B := by
    rw [Finset.disjoint_left]; intro x hxA hxB
    simp only [A, B, Finset.mem_Icc] at hxA hxB; omega
  have hunion : A ∪ B = Finset.Icc (1 : ℤ) (2 * N) := by
    ext x; simp only [A, B, Finset.mem_union, Finset.mem_Icc]; omega
  have hcard : A.card = B.card := by
    simp only [A, B, Int.card_Icc]; omega
  have hM : M N ≤ MaxOverlap A B := Nat.sInf_le ⟨A, B, hdisj, hunion, hcard, rfl⟩
  have hMax : MaxOverlap A B ≤ A.card := ciSup_le fun k => by
    unfold Overlap; rw [Finset.product_eq_sprod]
    refine Finset.card_le_card_of_injOn Prod.fst (fun p hp => ?_) (fun p hp q hq h => ?_)
    · rw [Finset.mem_coe] at hp ⊢
      exact (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1
    · rw [Finset.mem_coe] at hp hq
      have hp2 := (Finset.mem_filter.mp hp).2
      have hq2 := (Finset.mem_filter.mp hq).2
      exact Prod.ext h (by omega)
  have hAc : A.card = N := by simp [A, Int.card_Icc]
  omega

private lemma minOverlapQuotient_bounds (N : ℕ) :
    0 ≤ MinOverlapQuotient N ∧ MinOverlapQuotient N ≤ 1 := by
  unfold MinOverlapQuotient
  constructor
  · exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  · by_cases hN : N = 0
    · simp [hN]
    · rw [div_le_one (by exact_mod_cast Nat.pos_of_ne_zero hN)]
      exact_mod_cast M_le_self N

theorem erdos_36.variants.upper :
    ∃ (c : ℝ), c < 0.380926853433087 ∧ atTop.limsup MinOverlapQuotient ≤ c ∧ c =
      erdos_36.variants.upper.answer := by
  refine ⟨erdos_36.variants.upper.answer, ?_, ?_, rfl⟩
  · norm_num [erdos_36.variants.upper.answer]
  · refine le_of_forall_pos_le_add fun ε hε => ?_
    have hcob : atTop.IsCoboundedUnder (· ≤ ·) MinOverlapQuotient :=
      ⟨0, fun a ha => by
        obtain ⟨N, hN⟩ := (Filter.eventually_map.mp ha).exists
        exact le_trans (minOverlapQuotient_bounds N).1 hN⟩
    refine Filter.limsup_le_of_le hcob ?_
    set δ := ε / 4
    have hδ : 0 < δ := by dsimp only [δ]; linarith
    obtain ⟨N₁, hN₁⟩ := exists_nat_gt (108 / δ ^ 4)
    obtain ⟨N₂, hN₂⟩ := exists_nat_gt (8 * (K_cert : ℝ) / ε)
    refine Filter.eventually_atTop.mpr ⟨max (max K_cert N₁) (max N₂ 1), fun N hN => ?_⟩
    have hNK : K_cert ≤ 2 * N := by
      have : K_cert ≤ N := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hN
      omega
    have hN1' : 108 / δ ^ 4 < (N : ℝ) := lt_of_lt_of_le hN₁ (by
      exact_mod_cast le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hN)
    have hN2' : 8 * (K_cert : ℝ) / ε < (N : ℝ) := lt_of_lt_of_le hN₂ (by
      exact_mod_cast le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hN)
    have hNpos : (0 : ℝ) < (N : ℝ) := by
      have : 1 ≤ N := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hN
      exact_mod_cast this
    have hgood := exists_good_partition N δ hδ hNK hN1'
    unfold MinOverlapQuotient
    rw [div_le_iff₀ hNpos]
    have hKterm : 2 * (K_cert : ℝ) < (ε / 4) * (N : ℝ) := by
      have := (div_lt_iff₀ hε).mp hN2'
      linarith
    dsimp only [δ] at hgood
    linarith

end Erdos36
