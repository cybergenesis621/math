/-
nütz Stage-3 Breakthrough:
  Complete Universal Proof of Zhi-Wei Sun's Open Conjecture `OeisA189286.conjecture_3`
  (`FormalConjectures/OEIS/189286.lean`, `@[category research open, AMS 11]`, proposed Apr 19 2011;
  left open right below `conjecture_1` which Epoch Research's prover solved in arXiv:2608.11941):

    For any positive integer n,
      a(n) = (∑_{k=0}^n C(6k, 3k) C(3k, k) C(6(n-k), 3(n-k)) C(3(n-k), n-k)) / ((2n - 1) C(3n, n))
    is an integer multiple of 8, and a(n) / 8 is odd if and only if n is a power of two.

  Method (100% elementary, zero `sorry`, zero `native_decide`, strictly standard Lean axioms):
    1. Purely algebraic Clausen identity (no complex analysis or power-series convergence):
         ∑_{k=0}^n t(k) t(n - k) = ∑_{m=0}^n c(m) C(m, n - m) (-432)^(n - m)
       where t(k) = C(6k, 3k) C(3k, k) and c(m) = C(6m, 3m) C(3m, m) C(2m, m).
       Proved by showing both sides satisfy the exact same 3-term recurrence:
         - LHS via a 4-line Finset.sum symmetry elimination of C(n) = ∑ k^2 t(k) t(n-k)
           with an exact magic cancellation leaving constant coefficient 864.
         - RHS via the single-monomial Zeilberger telescoping certificate G(n, m) = -n m^2 F(n, m).
    2. Term-by-term integrality (proving `conjecture_1` cleanly along the way):
       For every 1 ≤ n and ⌈n/2⌉ ≤ m ≤ n,
         (2n - 1) C(3n, n) ∣ c(m) C(m, n - m) 432^(n - m),
       proved by Legendre's formula and an elementary pointwise Landau floor-function inequality
       for every prime power q = p^i (with the single q = 3 negative residual -1 absorbed by 3^(3(n-m))).
    3. Exact 2-adic ultrametric dominance on the Clausen sum:
       By Kummer/Legendre at p = 2, v_2(c(m)) = 3 s_2(m), where s_2 is the binary digit sum.
       For every m < n, v_2(F(n, m)) ≥ 3 s_2(m) + 4(n - m) ≥ 3 s_2(n) + (n - m) > 3 s_2(n) = v_2(F(n, n)).
       Hence v_2(conv(n)) = 3 s_2(n), and subtracting v_2((2n - 1) C(3n, n)) = 2 s_2(n) - s_2(3n) yields:
         v_2(a(n)) = s_2(n) + s_2(3n) ≥ 1 + 2 = 3,
       with equality v_2(a(n)) = 3 iff s_2(n) = 1 iff ∃ k, n = 2^k.
-/
module

public import FormalConjecturesUtil

@[expose] public section

open scoped BigOperators
open Finset Nat

namespace OeisA189286

/-- Verbatim definition from `FormalConjectures/OEIS/189286.lean`. -/
def tTerm (k : ℕ) : ℚ := ((6 * k).choose (3 * k) * (3 * k).choose k : ℕ)

/-- Verbatim definition from `FormalConjectures/OEIS/189286.lean`. -/
def a (n : ℕ) : ℚ :=
  (∑ k ∈ Finset.range (n + 1), tTerm k * tTerm (n - k)) /
    (((2 * (n : ℚ)) - 1) * ((3 * n).choose n : ℚ))

/-! ### Section 1: Basic Combinatorial Sequences and Recurrences -/

private def tNat (k : ℕ) : ℕ := (6 * k).choose (3 * k) * (3 * k).choose k

private def cNat (m : ℕ) : ℕ := (6 * m).choose (3 * m) * (3 * m).choose m * (2 * m).choose m

private lemma tNat_pos (k : ℕ) : 0 < tNat k :=
  Nat.mul_pos (Nat.choose_pos (by omega)) (Nat.choose_pos (by omega))

private lemma cNat_pos (m : ℕ) : 0 < cNat m :=
  Nat.mul_pos (tNat_pos m) (Nat.choose_pos (by omega))

private lemma tNat_mul_fac (k : ℕ) :
    tNat k * (3 * k)! * (2 * k)! * k ! = (6 * k)! := by
  have h1 : (6 * k).choose (3 * k) * (3 * k)! * (3 * k)! = (6 * k)! := by
    have := Nat.choose_mul_factorial_mul_factorial (show 3 * k ≤ 6 * k by omega)
    simpa [show 6 * k - 3 * k = 3 * k by omega] using this
  have h2 : (3 * k).choose k * k ! * (2 * k)! = (3 * k)! := by
    have := Nat.choose_mul_factorial_mul_factorial (show k ≤ 3 * k by omega)
    simpa [show 3 * k - k = 2 * k by omega] using this
  calc tNat k * (3 * k)! * (2 * k)! * k !
      = (6 * k).choose (3 * k) * (3 * k)! * ((3 * k).choose k * k ! * (2 * k)!) := by
          unfold tNat; ring
    _ = (6 * k).choose (3 * k) * (3 * k)! * (3 * k)! := by rw [h2]
    _ = (6 * k)! := h1

private lemma tNat_succ (k : ℕ) :
    (k + 1) ^ 2 * tNat (k + 1) = 12 * (6 * k + 1) * (6 * k + 5) * tNat k := by
  have hfac_ne : (3 * k)! * (2 * k)! * k ! ≠ 0 := by positivity
  have h6 : (6 * (k + 1))! =
      (6 * k + 6) * (6 * k + 5) * (6 * k + 4) * (6 * k + 3) * (6 * k + 2) * (6 * k + 1) * (6 * k)! := by
    rw [show 6 * (k + 1) = (6 * k + 5) + 1 by omega, Nat.factorial_succ,
        show 6 * k + 5 = (6 * k + 4) + 1 by omega, Nat.factorial_succ,
        show 6 * k + 4 = (6 * k + 3) + 1 by omega, Nat.factorial_succ,
        show 6 * k + 3 = (6 * k + 2) + 1 by omega, Nat.factorial_succ,
        show 6 * k + 2 = (6 * k + 1) + 1 by omega, Nat.factorial_succ,
        show 6 * k + 1 = (6 * k) + 1 by omega, Nat.factorial_succ]
    ring
  have h3 : (3 * (k + 1))! = (3 * k + 3) * (3 * k + 2) * (3 * k + 1) * (3 * k)! := by
    rw [show 3 * (k + 1) = (3 * k + 2) + 1 by omega, Nat.factorial_succ,
        show 3 * k + 2 = (3 * k + 1) + 1 by omega, Nat.factorial_succ,
        show 3 * k + 1 = (3 * k) + 1 by omega, Nat.factorial_succ]
    ring
  have h2 : (2 * (k + 1))! = (2 * k + 2) * (2 * k + 1) * (2 * k)! := by
    rw [show 2 * (k + 1) = (2 * k + 1) + 1 by omega, Nat.factorial_succ,
        show 2 * k + 1 = (2 * k) + 1 by omega, Nat.factorial_succ]
    ring
  have h1 : (k + 1)! = (k + 1) * k ! := Nat.factorial_succ k
  have hmul : ((k + 1) ^ 2 * tNat (k + 1)) * ((3 * k + 3) * (3 * k + 2) * (3 * k + 1) *
      (2 * k + 2) * (2 * k + 1) * (k + 1) * ((3 * k)! * (2 * k)! * k !)) =
      (12 * (6 * k + 1) * (6 * k + 5) * tNat k) * ((3 * k + 3) * (3 * k + 2) * (3 * k + 1) *
      (2 * k + 2) * (2 * k + 1) * (k + 1) * ((3 * k)! * (2 * k)! * k !)) := by
    have hL : tNat (k + 1) * (3 * (k + 1))! * (2 * (k + 1))! * (k + 1)! = (6 * (k + 1))! :=
      tNat_mul_fac (k + 1)
    have hR : tNat k * (3 * k)! * (2 * k)! * k ! = (6 * k)! := tNat_mul_fac k
    have hL' : tNat (k + 1) * ((3 * k + 3) * (3 * k + 2) * (3 * k + 1) *
        (2 * k + 2) * (2 * k + 1) * (k + 1) * ((3 * k)! * (2 * k)! * k !)) =
        (6 * k + 6) * (6 * k + 5) * (6 * k + 4) * (6 * k + 3) * (6 * k + 2) * (6 * k + 1) *
        (tNat k * (3 * k)! * (2 * k)! * k !) := by
      calc tNat (k + 1) * ((3 * k + 3) * (3 * k + 2) * (3 * k + 1) *
              (2 * k + 2) * (2 * k + 1) * (k + 1) * ((3 * k)! * (2 * k)! * k !))
          = tNat (k + 1) * (3 * (k + 1))! * (2 * (k + 1))! * (k + 1)! := by rw [h3, h2, h1]; ring
        _ = (6 * (k + 1))! := hL
        _ = (6 * k + 6) * (6 * k + 5) * (6 * k + 4) * (6 * k + 3) * (6 * k + 2) * (6 * k + 1) * (6 * k)! := h6
        _ = _ := by rw [← hR]
    calc ((k + 1) ^ 2 * tNat (k + 1)) * ((3 * k + 3) * (3 * k + 2) * (3 * k + 1) *
            (2 * k + 2) * (2 * k + 1) * (k + 1) * ((3 * k)! * (2 * k)! * k !))
        = (k + 1) ^ 2 * (tNat (k + 1) * ((3 * k + 3) * (3 * k + 2) * (3 * k + 1) *
            (2 * k + 2) * (2 * k + 1) * (k + 1) * ((3 * k)! * (2 * k)! * k !))) := by ring
      _ = (k + 1) ^ 2 * ((6 * k + 6) * (6 * k + 5) * (6 * k + 4) * (6 * k + 3) * (6 * k + 2) * (6 * k + 1) *
            (tNat k * (3 * k)! * (2 * k)! * k !)) := by rw [hL']
      _ = _ := by ring
  exact Nat.eq_of_mul_eq_mul_right (by positivity) hmul

private lemma central_succ (m : ℕ) :
    (m + 1) * (2 * (m + 1)).choose (m + 1) = 2 * (2 * m + 1) * (2 * m).choose m := by
  have h1 : (2 * (m + 1)).choose (m + 1) * (m + 1)! * (m + 1)! = (2 * (m + 1))! := by
    have := Nat.choose_mul_factorial_mul_factorial (show m + 1 ≤ 2 * (m + 1) by omega)
    simpa [show 2 * (m + 1) - (m + 1) = m + 1 by omega] using this
  have h2 : (2 * m).choose m * m ! * m ! = (2 * m)! := by
    have := Nat.choose_mul_factorial_mul_factorial (show m ≤ 2 * m by omega)
    simpa [show 2 * m - m = m by omega] using this
  have h2f : (2 * (m + 1))! = (2 * m + 2) * (2 * m + 1) * (2 * m)! := by
    rw [show 2 * (m + 1) = (2 * m + 1) + 1 by omega, Nat.factorial_succ,
        show 2 * m + 1 = (2 * m) + 1 by omega, Nat.factorial_succ]
    ring
  have hmul : ((m + 1) * (2 * (m + 1)).choose (m + 1)) * ((m + 1) * (m ! * m !)) =
      (2 * (2 * m + 1) * (2 * m).choose m) * ((m + 1) * (m ! * m !)) := by
    calc ((m + 1) * (2 * (m + 1)).choose (m + 1)) * ((m + 1) * (m ! * m !))
        = (2 * (m + 1)).choose (m + 1) * (m + 1)! * (m + 1)! := by
            rw [Nat.factorial_succ]; ring
      _ = (2 * (m + 1))! := h1
      _ = (2 * m + 2) * (2 * m + 1) * (2 * m)! := h2f
      _ = (2 * m + 2) * (2 * m + 1) * ((2 * m).choose m * m ! * m !) := by rw [← h2]
      _ = (2 * (2 * m + 1) * (2 * m).choose m) * ((m + 1) * (m ! * m !)) := by ring
  exact Nat.eq_of_mul_eq_mul_right (by positivity) hmul

private lemma cNat_succ (m : ℕ) :
    (m + 1) ^ 3 * cNat (m + 1) =
      24 * (2 * m + 1) * (6 * m + 1) * (6 * m + 5) * cNat m := by
  have ht := tNat_succ m
  have hc := central_succ m
  calc (m + 1) ^ 3 * cNat (m + 1)
      = ((m + 1) ^ 2 * tNat (m + 1)) * ((m + 1) * (2 * (m + 1)).choose (m + 1)) := by
          unfold cNat tNat; ring
    _ = (12 * (6 * m + 1) * (6 * m + 5) * tNat m) * (2 * (2 * m + 1) * (2 * m).choose m) := by
          rw [ht, hc]
    _ = 24 * (2 * m + 1) * (6 * m + 1) * (6 * m + 5) * cNat m := by
          unfold cNat tNat; ring

/-! ### Section 2: 3-Term Recurrence for the Self-Convolution LHS -/

private def lhsNat (n : ℕ) : ℕ :=
  ∑ k ∈ Finset.range (n + 1), tNat k * tNat (n - k)

private def AInt (n : ℕ) : ℤ :=
  ∑ k ∈ Finset.range (n + 1), (tNat k : ℤ) * (tNat (n - k) : ℤ)

private def BInt (n : ℕ) : ℤ :=
  ∑ k ∈ Finset.range (n + 1), (k : ℤ) * (tNat k : ℤ) * (tNat (n - k) : ℤ)

private def CInt (n : ℕ) : ℤ :=
  ∑ k ∈ Finset.range (n + 1), (k : ℤ) ^ 2 * (tNat k : ℤ) * (tNat (n - k) : ℤ)

private def EInt (n : ℕ) : ℤ :=
  ∑ k ∈ Finset.range (n + 1), (k : ℤ) * ((n - k : ℕ) : ℤ) * (tNat k : ℤ) * (tNat (n - k) : ℤ)

private lemma AInt_eq_lhsNat (n : ℕ) : AInt n = (lhsNat n : ℤ) := by
  simp [AInt, lhsNat]

private lemma two_mul_BInt (n : ℕ) : 2 * BInt n = (n : ℤ) * AInt n := by
  have href : BInt n =
      ∑ k ∈ Finset.range (n + 1), ((n - k : ℕ) : ℤ) * (tNat k : ℤ) * (tNat (n - k) : ℤ) := by
    unfold BInt
    rw [← Finset.sum_range_reflect]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk' : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    simp only [Nat.add_sub_cancel, Nat.sub_sub_self hk']
    ring
  calc 2 * BInt n
      = BInt n + BInt n := by ring
    _ = (∑ k ∈ Finset.range (n + 1), (k : ℤ) * (tNat k : ℤ) * (tNat (n - k) : ℤ)) +
        (∑ k ∈ Finset.range (n + 1), ((n - k : ℕ) : ℤ) * (tNat k : ℤ) * (tNat (n - k) : ℤ)) := by
          conv_lhs => arg 2; rw [href]
          rfl
    _ = ∑ k ∈ Finset.range (n + 1), ((k : ℤ) + ((n - k : ℕ) : ℤ)) * (tNat k : ℤ) * (tNat (n - k) : ℤ) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun k _ => by ring
    _ = ∑ k ∈ Finset.range (n + 1), (n : ℤ) * ((tNat k : ℤ) * (tNat (n - k) : ℤ)) := by
          refine Finset.sum_congr rfl fun k hk => ?_
          have hk' : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
          have hadd : (k : ℤ) + ((n - k : ℕ) : ℤ) = (n : ℤ) := by omega
          rw [hadd]; ring
    _ = (n : ℤ) * AInt n := by rw [← Finset.mul_sum]; rfl

private lemma two_CInt_add_two_EInt (n : ℕ) :
    2 * CInt n + 2 * EInt n = (n : ℤ) ^ 2 * AInt n := by
  have href : CInt n =
      ∑ k ∈ Finset.range (n + 1), ((n - k : ℕ) : ℤ) ^ 2 * (tNat k : ℤ) * (tNat (n - k) : ℤ) := by
    unfold CInt
    rw [← Finset.sum_range_reflect]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk' : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    simp only [Nat.add_sub_cancel, Nat.sub_sub_self hk']
    ring
  calc 2 * CInt n + 2 * EInt n
      = CInt n + CInt n + 2 * EInt n := by ring
    _ = (∑ k ∈ Finset.range (n + 1), (k : ℤ) ^ 2 * (tNat k : ℤ) * (tNat (n - k) : ℤ)) +
        (∑ k ∈ Finset.range (n + 1), ((n - k : ℕ) : ℤ) ^ 2 * (tNat k : ℤ) * (tNat (n - k) : ℤ)) +
        (∑ k ∈ Finset.range (n + 1), 2 * ((k : ℤ) * ((n - k : ℕ) : ℤ) * (tNat k : ℤ) * (tNat (n - k) : ℤ))) := by
          conv_lhs => arg 1; arg 2; rw [href]
          rw [EInt, Finset.mul_sum]; rfl
    _ = ∑ k ∈ Finset.range (n + 1),
          ((k : ℤ) + ((n - k : ℕ) : ℤ)) ^ 2 * ((tNat k : ℤ) * (tNat (n - k) : ℤ)) := by
          rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun k _ => by ring
    _ = ∑ k ∈ Finset.range (n + 1), (n : ℤ) ^ 2 * ((tNat k : ℤ) * (tNat (n - k) : ℤ)) := by
          refine Finset.sum_congr rfl fun k hk => ?_
          have hk' : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
          have hadd : (k : ℤ) + ((n - k : ℕ) : ℤ) = (n : ℤ) := by omega
          rw [hadd]
    _ = (n : ℤ) ^ 2 * AInt n := by rw [← Finset.mul_sum]; rfl

private lemma two_sum_k2_mul_sub (n : ℕ) :
    2 * (∑ k ∈ Finset.range (n + 1),
      (k : ℤ) ^ 2 * ((n - k : ℕ) : ℤ) * (tNat k : ℤ) * (tNat (n - k) : ℤ)) =
      (n : ℤ) * EInt n := by
  set S := ∑ k ∈ Finset.range (n + 1),
    (k : ℤ) ^ 2 * ((n - k : ℕ) : ℤ) * (tNat k : ℤ) * (tNat (n - k) : ℤ)
  have href : S = ∑ k ∈ Finset.range (n + 1),
      ((n - k : ℕ) : ℤ) ^ 2 * (k : ℤ) * (tNat k : ℤ) * (tNat (n - k) : ℤ) := by
    show ∑ k ∈ Finset.range (n + 1), _ = _
    rw [← Finset.sum_range_reflect]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk' : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    simp only [Nat.add_sub_cancel, Nat.sub_sub_self hk']
    ring
  calc 2 * S = S + S := by ring
    _ = (∑ k ∈ Finset.range (n + 1),
          (k : ℤ) ^ 2 * ((n - k : ℕ) : ℤ) * (tNat k : ℤ) * (tNat (n - k) : ℤ)) +
        (∑ k ∈ Finset.range (n + 1),
          ((n - k : ℕ) : ℤ) ^ 2 * (k : ℤ) * (tNat k : ℤ) * (tNat (n - k) : ℤ)) := by
          conv_lhs => arg 2; rw [href]
    _ = ∑ k ∈ Finset.range (n + 1),
          ((k : ℤ) + ((n - k : ℕ) : ℤ)) * ((k : ℤ) * ((n - k : ℕ) : ℤ) * (tNat k : ℤ) * (tNat (n - k) : ℤ)) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun k _ => by ring
    _ = ∑ k ∈ Finset.range (n + 1),
          (n : ℤ) * ((k : ℤ) * ((n - k : ℕ) : ℤ) * (tNat k : ℤ) * (tNat (n - k) : ℤ)) := by
          refine Finset.sum_congr rfl fun k hk => ?_
          have hk' : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
          have hadd : (k : ℤ) + ((n - k : ℕ) : ℤ) = (n : ℤ) := by omega
          rw [hadd]
    _ = (n : ℤ) * EInt n := by rw [← Finset.mul_sum]; rfl

private lemma tNat_succ_int (j : ℕ) :
    ((j + 1 : ℕ) : ℤ) ^ 2 * (tNat (j + 1) : ℤ) =
      (432 * (j : ℤ) ^ 2 + 432 * (j : ℤ) + 60) * (tNat j : ℤ) := by
  have h := congrArg (Nat.cast (R := ℤ)) (tNat_succ j)
  push_cast at h ⊢
  linear_combination h

private lemma CInt_succ (n : ℕ) :
    CInt (n + 1) = 432 * CInt n + (216 * (n : ℤ) + 60) * AInt n := by
  conv_lhs => unfold CInt
  rw [Finset.sum_range_succ']
  simp only [Nat.cast_zero, zero_pow (by omega : 2 ≠ 0), zero_mul, add_zero]
  have hstep : ∑ j ∈ Finset.range (n + 1),
      ((j + 1 : ℕ) : ℤ) ^ 2 * (tNat (j + 1) : ℤ) * (tNat (n + 1 - (j + 1)) : ℤ) =
      432 * CInt n + 432 * BInt n + 60 * AInt n := by
    have h1 : ∀ j ∈ Finset.range (n + 1),
        ((j + 1 : ℕ) : ℤ) ^ 2 * (tNat (j + 1) : ℤ) * (tNat (n + 1 - (j + 1)) : ℤ) =
        432 * ((j : ℤ) ^ 2 * (tNat j : ℤ) * (tNat (n - j) : ℤ)) +
        432 * ((j : ℤ) * (tNat j : ℤ) * (tNat (n - j) : ℤ)) +
        60 * ((tNat j : ℤ) * (tNat (n - j) : ℤ)) := by
      intro j _
      rw [Nat.succ_sub_succ_eq_sub, tNat_succ_int j]
      ring
    rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, Finset.sum_add_distrib,
        ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum]
    rfl
  rw [hstep]
  have hB := two_mul_BInt n
  linear_combination 216 * hB

private lemma eq2_succ (n : ℕ) :
    ((n + 1 : ℕ) : ℤ) ^ 3 * AInt (n + 1) - 2 * ((n + 1 : ℕ) : ℤ) * CInt (n + 1) =
      432 * ((n : ℤ) + 2) * ((n : ℤ) ^ 2 * AInt n - 2 * CInt n) + 120 * (n : ℤ) * AInt n := by
  set S := ∑ k ∈ Finset.range (n + 2),
    (k : ℤ) ^ 2 * ((n + 1 - k : ℕ) : ℤ) * (tNat k : ℤ) * (tNat (n + 1 - k) : ℤ)
  have hL1 := two_sum_k2_mul_sub (n + 1)
  have hL2 := two_CInt_add_two_EInt (n + 1)
  have h4S : 4 * S = ((n + 1 : ℕ) : ℤ) ^ 3 * AInt (n + 1) - 2 * ((n + 1 : ℕ) : ℤ) * CInt (n + 1) := by
    have hL1' : 2 * S = ((n + 1 : ℕ) : ℤ) * EInt (n + 1) := hL1
    linear_combination 2 * hL1' + ((n + 1 : ℕ) : ℤ) * hL2
  have hS_shift : S =
      432 * (∑ j ∈ Finset.range (n + 1),
          (j : ℤ) ^ 2 * ((n - j : ℕ) : ℤ) * (tNat j : ℤ) * (tNat (n - j) : ℤ)) +
      432 * EInt n +
      60 * (∑ j ∈ Finset.range (n + 1),
          ((n - j : ℕ) : ℤ) * (tNat j : ℤ) * (tNat (n - j) : ℤ)) := by
    change ∑ k ∈ Finset.range ((n + 1) + 1), _ = _
    rw [Finset.sum_range_succ']
    simp only [Nat.cast_zero, zero_pow (by omega : 2 ≠ 0), zero_mul, add_zero]
    have h1 : ∀ j ∈ Finset.range (n + 1),
        ((j + 1 : ℕ) : ℤ) ^ 2 * ((n + 1 - (j + 1) : ℕ) : ℤ) * (tNat (j + 1) : ℤ) * (tNat (n + 1 - (j + 1)) : ℤ) =
        432 * ((j : ℤ) ^ 2 * ((n - j : ℕ) : ℤ) * (tNat j : ℤ) * (tNat (n - j) : ℤ)) +
        432 * ((j : ℤ) * ((n - j : ℕ) : ℤ) * (tNat j : ℤ) * (tNat (n - j) : ℤ)) +
        60 * (((n - j : ℕ) : ℤ) * (tNat j : ℤ) * (tNat (n - j) : ℤ)) := by
      intro j _
      rw [Nat.succ_sub_succ_eq_sub]
      have ht := tNat_succ_int j
      calc ((j + 1 : ℕ) : ℤ) ^ 2 * ((n - j : ℕ) : ℤ) * (tNat (j + 1) : ℤ) * (tNat (n - j) : ℤ)
          = (((j + 1 : ℕ) : ℤ) ^ 2 * (tNat (j + 1) : ℤ)) * (((n - j : ℕ) : ℤ) * (tNat (n - j) : ℤ)) := by ring
        _ = ((432 * (j : ℤ) ^ 2 + 432 * (j : ℤ) + 60) * (tNat j : ℤ)) *
              (((n - j : ℕ) : ℤ) * (tNat (n - j) : ℤ)) := by rw [ht]
        _ = _ := by ring
    rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, Finset.sum_add_distrib,
        ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum]
    rfl
  have hS3 : ∑ j ∈ Finset.range (n + 1),
      ((n - j : ℕ) : ℤ) * (tNat j : ℤ) * (tNat (n - j) : ℤ) = BInt n := by
    unfold BInt
    rw [← Finset.sum_range_reflect]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hj' : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    simp only [Nat.add_sub_cancel, Nat.sub_sub_self hj']
    ring
  have hS1 := two_sum_k2_mul_sub n
  have hEn := two_CInt_add_two_EInt n
  have hBn := two_mul_BInt n
  rw [hS3] at hS_shift
  linear_combination -h4S + 4 * hS_shift + 864 * hS1 + 432 * ((n : ℤ) + 2) * hEn + 120 * hBn

private lemma CInt_elim (n : ℕ) :
    864 * CInt n =
      (432 * ((n + 1 : ℕ) : ℤ) ^ 3 - 624 * ((n + 1 : ℕ) : ℤ) + 312) * AInt n -
      ((n + 1 : ℕ) : ℤ) ^ 3 * AInt (n + 1) := by
  have h1 := CInt_succ n
  have h2 := eq2_succ n
  push_cast at h2 ⊢
  linear_combination h2 + 2 * ((n : ℤ) + 1) * h1

private lemma lhs_rec (n : ℕ) :
    ((n + 2 : ℕ) : ℤ) ^ 3 * AInt (n + 2) -
      24 * (2 * ((n + 2 : ℕ) : ℤ) - 1) * (18 * ((n + 2 : ℕ) : ℤ) ^ 2 - 18 * ((n + 2 : ℕ) : ℤ) + 5) * AInt (n + 1) +
      20736 * (((n + 2 : ℕ) : ℤ) - 1) * (3 * ((n + 2 : ℕ) : ℤ) - 1) * (3 * ((n + 2 : ℕ) : ℤ) - 5) * AInt n = 0 := by
  have hc0 := CInt_elim n
  have hc1 := CInt_elim (n + 1)
  have hcs := CInt_succ n
  push_cast at hc0 hc1 hcs ⊢
  linear_combination hc1 - 864 * hcs - 432 * hc0

/-! ### Section 3: Clausen RHS and Single-Monomial Zeilberger Telescoping -/

private def F2 (n m : ℕ) : ℤ :=
  if m ≤ n then (cNat m : ℤ) * ((m.choose (n - m) : ℕ) : ℤ) * (-432 : ℤ) ^ (n - m) else 0

private def G2 (n m : ℕ) : ℤ :=
  -(n : ℤ) * (m : ℤ) ^ 2 * F2 n m

private def rhsInt (n : ℕ) : ℤ :=
  ∑ m ∈ Finset.range (n + 1), F2 n m

private lemma choose_step_int (m r : ℕ) :
    ((r + 1 : ℕ) : ℤ) * ((m.choose (r + 1) : ℕ) : ℤ) =
      ((m : ℤ) - (r : ℤ)) * ((m.choose r : ℕ) : ℤ) := by
  by_cases hr : r + 1 ≤ m
  · have hnat : (r + 1) * m.choose (r + 1) = (m - r) * m.choose r := by
      have h1 := Nat.choose_mul_factorial_mul_factorial hr
      have h2 := Nat.choose_mul_factorial_mul_factorial (show r ≤ m by omega)
      have hsub : m - r = (m - (r + 1)) + 1 := by omega
      have hmul : ((r + 1) * m.choose (r + 1)) * (r ! * (m - (r + 1))!) =
          ((m - r) * m.choose r) * (r ! * (m - (r + 1))!) := by
        calc ((r + 1) * m.choose (r + 1)) * (r ! * (m - (r + 1))!)
            = m.choose (r + 1) * (r + 1)! * (m - (r + 1))! := by rw [Nat.factorial_succ]; ring
          _ = m ! := h1
          _ = m.choose r * r ! * (m - r)! := h2.symm
          _ = m.choose r * r ! * ((m - r) * (m - (r + 1))!) := by
                conv_lhs => rw [hsub, Nat.factorial_succ, ← hsub]
          _ = ((m - r) * m.choose r) * (r ! * (m - (r + 1))!) := by ring
      exact Nat.eq_of_mul_eq_mul_right (by positivity) hmul
    have hcast := congrArg (Nat.cast (R := ℤ)) hnat
    push_cast [Nat.cast_sub (show r ≤ m by omega)] at hcast
    exact hcast
  · have h0 : m.choose (r + 1) = 0 := Nat.choose_eq_zero_of_lt (by omega)
    rw [h0]
    by_cases hmr : m = r
    · subst hmr; simp
    · have h0' : m.choose r = 0 := Nat.choose_eq_zero_of_lt (by omega)
      rw [h0']; simp

private lemma choose_succ_succ_int (m r : ℕ) :
    ((r + 1 : ℕ) : ℤ) * (((m + 1).choose (r + 1) : ℕ) : ℤ) =
      ((m + 1 : ℕ) : ℤ) * ((m.choose r : ℕ) : ℤ) := by
  have h := Nat.add_one_mul_choose_eq m r
  have hcast := congrArg (Nat.cast (R := ℤ)) h
  push_cast at hcast ⊢
  linear_combination -hcast

private lemma F2_telescope (n m : ℕ) (hm : m ≤ n + 2) :
    ((n + 2 : ℕ) : ℤ) ^ 3 * F2 (n + 2) m -
      24 * (2 * ((n + 2 : ℕ) : ℤ) - 1) * (18 * ((n + 2 : ℕ) : ℤ) ^ 2 - 18 * ((n + 2 : ℕ) : ℤ) + 5) * F2 (n + 1) m +
      20736 * (((n + 2 : ℕ) : ℤ) - 1) * (3 * ((n + 2 : ℕ) : ℤ) - 1) * (3 * ((n + 2 : ℕ) : ℤ) - 5) * F2 n m =
      G2 (n + 2) (m + 1) - G2 (n + 2) m := by
  by_cases hmn : m = n + 2
  · subst hmn
    simp [F2, G2]
    ring
  · by_cases hmn1 : m = n + 1
    · subst hmn1
      have hne : ((n + 2 : ℕ) : ℤ) ≠ 0 := by positivity
      apply mul_left_cancel₀ hne
      have hc := congrArg (Nat.cast (R := ℤ)) (cNat_succ (n + 1))
      push_cast at hc
      have hF2_n2 : F2 (n + 2) (n + 2) = (cNat (n + 2) : ℤ) := by simp [F2]
      have hF2_n2_1 : F2 (n + 2) (n + 1) = (cNat (n + 1) : ℤ) * ((n + 1 : ℕ) : ℤ) * (-432) := by
        simp [F2, show n + 2 - (n + 1) = 1 by omega]
      have hF2_n1 : F2 (n + 1) (n + 1) = (cNat (n + 1) : ℤ) := by simp [F2]
      have hF2_n0 : F2 n (n + 1) = 0 := by simp [F2]
      simp only [G2, hF2_n2, hF2_n2_1, hF2_n1, hF2_n0]
      push_cast
      linear_combination ((n : ℤ) + 2) * hc
    · have hle : m + 2 ≤ n + 2 := by omega
      set r := n - m
      have hn_eq : n = m + r := by omega
      have hsub2 : n + 2 - m = r + 2 := by omega
      have hsub1 : n + 1 - m = r + 1 := by omega
      have hsub0 : n - m = r := by omega
      have hsub_next : n + 2 - (m + 1) = r + 1 := by omega
      have hF2_2 : F2 (n + 2) m = (cNat m : ℤ) * ((m.choose (r + 2) : ℕ) : ℤ) * (-432) ^ (r + 2) := by
        simp [F2, show m ≤ n + 2 by omega, hsub2]
      have hF2_1 : F2 (n + 1) m = (cNat m : ℤ) * ((m.choose (r + 1) : ℕ) : ℤ) * (-432) ^ (r + 1) := by
        simp [F2, show m ≤ n + 1 by omega, hsub1]
      have hF2_0 : F2 n m = (cNat m : ℤ) * ((m.choose r : ℕ) : ℤ) * (-432) ^ r := by
        simp [F2, show m ≤ n by omega, hsub0]
      have hF2_next : F2 (n + 2) (m + 1) =
          (cNat (m + 1) : ℤ) * (((m + 1).choose (r + 1) : ℕ) : ℤ) * (-432) ^ (r + 1) := by
        simp [F2, show m + 1 ≤ n + 2 by omega, hsub_next]
      have hscale_ne : ((m + 1 : ℕ) : ℤ) * ((r + 1 : ℕ) : ℤ) * ((r + 2 : ℕ) : ℤ) ≠ 0 := by
        positivity
      apply mul_left_cancel₀ hscale_ne
      have hc := congrArg (Nat.cast (R := ℤ)) (cNat_succ m)
      have hb1 := choose_step_int m r
      have hb2 := choose_step_int m (r + 1)
      have hbs := choose_succ_succ_int m r
      have hpow2 : (-432 : ℤ) ^ (r + 2) = 186624 * (-432 : ℤ) ^ r := by rw [pow_add]; ring
      have hpow1 : (-432 : ℤ) ^ (r + 1) = -432 * (-432 : ℤ) ^ r := by rw [pow_succ]; ring
      simp only [G2, hF2_2, hF2_1, hF2_0, hF2_next, hpow2, hpow1]
      rw [hn_eq]
      push_cast at hc hb1 hb2 hbs ⊢
      have hb2' : ((r : ℤ) + 2) * ((m.choose (r + 2) : ℕ) : ℤ) =
          ((m : ℤ) - ((r : ℤ) + 1)) * ((m.choose (r + 1) : ℕ) : ℤ) := by
        linear_combination hb2
      have hC2 : ((r + 1 : ℤ) * (r + 2 : ℤ)) * ((m.choose (r + 2) : ℕ) : ℤ) =
          ((m : ℤ) - r) * ((m : ℤ) - r - 1) * ((m.choose r : ℕ) : ℤ) := by
        calc ((r + 1 : ℤ) * (r + 2 : ℤ)) * ((m.choose (r + 2) : ℕ) : ℤ)
            = (r + 1 : ℤ) * (((r : ℤ) + 2) * ((m.choose (r + 2) : ℕ) : ℤ)) := by ring
          _ = (r + 1 : ℤ) * (((m : ℤ) - ((r : ℤ) + 1)) * ((m.choose (r + 1) : ℕ) : ℤ)) := by rw [hb2']
          _ = ((m : ℤ) - r - 1) * ((r + 1 : ℤ) * ((m.choose (r + 1) : ℕ) : ℤ)) := by ring
          _ = ((m : ℤ) - r - 1) * (((m : ℤ) - r) * ((m.choose r : ℕ) : ℤ)) := by rw [hb1]
          _ = _ := by ring
      have hNext : ((m + 1 : ℤ) * (r + 1 : ℤ)) *
          ((m + 1 : ℤ) ^ 2 * (cNat (m + 1) : ℤ) * (((m + 1).choose (r + 1) : ℕ) : ℤ)) =
          24 * (2 * (m : ℤ) + 1) * (6 * (m : ℤ) + 1) * (6 * (m : ℤ) + 5) * (m + 1 : ℤ) *
          (cNat m : ℤ) * ((m.choose r : ℕ) : ℤ) := by
        calc ((m + 1 : ℤ) * (r + 1 : ℤ)) *
              ((m + 1 : ℤ) ^ 2 * (cNat (m + 1) : ℤ) * (((m + 1).choose (r + 1) : ℕ) : ℤ))
            = ((m + 1 : ℤ) ^ 3 * (cNat (m + 1) : ℤ)) *
              ((r + 1 : ℤ) * (((m + 1).choose (r + 1) : ℕ) : ℤ)) := by ring
          _ = (24 * (2 * (m : ℤ) + 1) * (6 * (m : ℤ) + 1) * (6 * (m : ℤ) + 5) * (cNat m : ℤ)) *
              ((m + 1 : ℤ) * ((m.choose r : ℕ) : ℤ)) := by rw [hc, hbs]
          _ = _ := by ring
      linear_combination
        186624 * (m + 1 : ℤ) * ((m : ℤ) + r + 2) * (((m : ℤ) + r + 2) ^ 2 - (m : ℤ) ^ 2) *
          (cNat m : ℤ) * (-432 : ℤ) ^ r * hC2 +
        10368 * (m + 1 : ℤ) * (r + 2 : ℤ) * (2 * ((m : ℤ) + r + 2) - 1) *
          (18 * ((m : ℤ) + r + 2) ^ 2 - 18 * ((m : ℤ) + r + 2) + 5) *
          (cNat m : ℤ) * (-432 : ℤ) ^ r * hb1 -
        432 * ((m : ℤ) + r + 2) * (r + 2 : ℤ) * (-432 : ℤ) ^ r * hNext

private lemma rhs_rec (n : ℕ) :
    ((n + 2 : ℕ) : ℤ) ^ 3 * rhsInt (n + 2) -
      24 * (2 * ((n + 2 : ℕ) : ℤ) - 1) * (18 * ((n + 2 : ℕ) : ℤ) ^ 2 - 18 * ((n + 2 : ℕ) : ℤ) + 5) * rhsInt (n + 1) +
      20736 * (((n + 2 : ℕ) : ℤ) - 1) * (3 * ((n + 2 : ℕ) : ℤ) - 1) * (3 * ((n + 2 : ℕ) : ℤ) - 5) * rhsInt n = 0 := by
  have hpad1 : rhsInt (n + 1) = ∑ m ∈ Finset.range (n + 3), F2 (n + 1) m := by
    conv_rhs => rw [Finset.sum_range_succ]
    simp [rhsInt, F2]
  have hpad0 : rhsInt n = ∑ m ∈ Finset.range (n + 3), F2 n m := by
    conv_rhs => rw [Finset.sum_range_succ, Finset.sum_range_succ]
    simp [rhsInt, F2]
  have hsum :
      ((n + 2 : ℕ) : ℤ) ^ 3 * rhsInt (n + 2) -
      24 * (2 * ((n + 2 : ℕ) : ℤ) - 1) * (18 * ((n + 2 : ℕ) : ℤ) ^ 2 - 18 * ((n + 2 : ℕ) : ℤ) + 5) * rhsInt (n + 1) +
      20736 * (((n + 2 : ℕ) : ℤ) - 1) * (3 * ((n + 2 : ℕ) : ℤ) - 1) * (3 * ((n + 2 : ℕ) : ℤ) - 5) * rhsInt n =
      ∑ m ∈ Finset.range (n + 3), (G2 (n + 2) (m + 1) - G2 (n + 2) m) := by
    rw [hpad1, hpad0]
    unfold rhsInt
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun m hm => ?_
    exact F2_telescope n m (Nat.lt_succ_iff.mp (Finset.mem_range.mp hm))
  rw [hsum, Finset.sum_range_sub (fun m => G2 (n + 2) m)]
  simp [G2, F2]

/-- **Clausen Self-Convolution Identity (Purely Algebraic):**
`∑_{k=0}^n t(k) t(n - k) = ∑_{m=0}^n c(m) C(m, n - m) (-432)^(n - m)` for all `n : ℕ`. -/
private theorem clausen_identity (n : ℕ) : AInt n = rhsInt n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    match n with
    | 0 => norm_num [AInt, rhsInt, F2, tNat, cNat]
    | 1 => norm_num [AInt, rhsInt, F2, tNat, cNat, Finset.sum_range_succ]; ring
    | k + 2 =>
      have h0 : AInt k = rhsInt k := ih k (by omega)
      have h1 : AInt (k + 1) = rhsInt (k + 1) := ih (k + 1) (by omega)
      have hL := lhs_rec k
      have hR := rhs_rec k
      rw [h0, h1] at hL
      have hne : ((k + 2 : ℕ) : ℤ) ^ 3 ≠ 0 := by positivity
      have hdiff : ((k + 2 : ℕ) : ℤ) ^ 3 * (AInt (k + 2) - rhsInt (k + 2)) = 0 := by linarith
      exact sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_left hne)

/-! ### Section 4: Term-by-Term Integrality via Pointwise Landau Floor Inequalities -/

private lemma floor_3_sub_1_2 (q x : ℕ) (hq : 0 < q) :
    3 * x / q ≤ x / q + 2 * x / q + 1 := by
  have h1 := Nat.div_add_mod x q
  have h2 := Nat.div_add_mod (2 * x) q
  have h3 := Nat.div_add_mod (3 * x) q
  have hm1 := Nat.mod_lt x hq
  have hm2 := Nat.mod_lt (2 * x) hq
  have hmul : q * (3 * x / q) < q * (x / q + 2 * x / q + 2) := by
    rw [Nat.mul_add, Nat.mul_add]
    omega
  have hlt : 3 * x / q < x / q + 2 * x / q + 2 := Nat.lt_of_mul_lt_mul_left hmul
  omega

private lemma floor_6_ge_3_add_one (q r : ℕ) (hq : 0 < q) (hr : q ≤ 6 * r) :
    3 * r / q + 1 ≤ 6 * r / q := by
  have h3 := Nat.div_add_mod (3 * r) q
  have h6 := Nat.div_add_mod (6 * r) q
  have hm3 := Nat.mod_lt (3 * r) hq
  have hm6 := Nat.mod_lt (6 * r) hq
  by_cases h0 : 3 * r < q
  · have hd3 : 3 * r / q = 0 := Nat.div_eq_of_lt h0
    have hd6 : 1 ≤ 6 * r / q := (Nat.le_div_iff_mul_le hq).mpr (by omega)
    omega
  · have hlt : q * (3 * r / q + 1) < q * (6 * r / q + 1) := by
      rw [Nat.mul_add, Nat.mul_add, mul_one]
      omega
    have := Nat.lt_of_mul_lt_mul_left hlt
    omega

private lemma landau_base_rem (q r s : ℕ) (hq : 0 < q) :
    3 * r / q + 3 * (r + s) / q ≤
      6 * r / q + (r + s) / q + 2 * (r + s) / q + (if r < s then 1 else 0) := by
  have h312 := floor_3_sub_1_2 q (r + s) hq
  by_cases hr : q ≤ 6 * r
  · have h63 := floor_6_ge_3_add_one q r hq hr
    omega
  · by_cases hrs : r < s
    · have h3le6 : 3 * r / q ≤ 6 * r / q := Nat.div_le_div_right (by omega)
      simp only [hrs, ↓reduceIte]
      omega
    · have h3rs : 3 * (r + s) < q := by omega
      have h0 : 3 * (r + s) / q = 0 := Nat.div_eq_of_lt h3rs
      have h3le6 : 3 * r / q ≤ 6 * r / q := Nat.div_le_div_right (by omega)
      rw [h0, add_zero]
      exact le_trans h3le6 (by simp [Nat.le_add_right, add_assoc])

private lemma landau_odd_ge_five_rem (q r s : ℕ) (hq : 5 ≤ q) (hqodd : Odd q)
    (hr : r < q) (hs : s < q) (hrs_pos : 1 ≤ r + s) (hdvd : q ∣ 2 * (r + s) - 1) :
    3 * r / q + 3 * (r + s) / q + 1 ≤
      6 * r / q + (r + s) / q + 2 * (r + s) / q + (if r < s then 1 else 0) := by
  have hqpos : 0 < q := by omega
  rcases hdvd with ⟨t, ht⟩
  rcases hqodd with ⟨u, hu⟩
  have ht_pos : 0 < t := by
    by_contra h0
    have : t = 0 := by omega
    subst this; simp at ht; omega
  have ht_lt : t < 4 := by
    by_contra h4
    have : 4 * q ≤ q * t := by nlinarith
    omega
  have ht_odd : t = 1 ∨ t = 3 := by
    have : (2 * (r + s) - 1) % 2 = 1 := by omega
    have : (q * t) % 2 = 1 := by omega
    have : t % 2 = 1 := by
      rcases Nat.mod_two_eq_zero_or_one t with h | h
      · exfalso; rw [Nat.mul_mod, h] at this; omega
      · exact h
    omega
  rcases ht_odd with rfl | rfl
  · -- Subcase I: 2*(r+s) = q + 1
    have hsum : 2 * (r + s) = q + 1 := by omega
    have hd1 : (r + s) / q = 0 := Nat.div_eq_of_lt (by omega)
    have hd2 : 2 * (r + s) / q = 1 := by
      have : 2 * (r + s) = q * 1 + 1 := by omega
      rw [this, Nat.mul_add_div hqpos, Nat.div_eq_of_lt (by omega)]
    have hd3 : 3 * (r + s) / q = 1 := by
      have hlo : 1 * q ≤ 3 * (r + s) := by omega
      have hhi : 3 * (r + s) < 2 * q := by omega
      have hge := (Nat.le_div_iff_mul_le hqpos).mpr hlo
      have hlt := (Nat.div_lt_iff_lt_mul hqpos).mpr hhi
      omega
    rw [hd1, hd2, hd3]
    by_cases hrs : r < s
    · have h3le6 : 3 * r / q ≤ 6 * r / q := Nat.div_le_div_right (by omega)
      simp only [hrs, ↓reduceIte]
      omega
    · have h6r : q ≤ 6 * r := by omega
      have h63 := floor_6_ge_3_add_one q r hqpos h6r
      omega
  · -- Subcase II: 2*(r+s) = 3*q + 1
    have hsum : 2 * (r + s) = 3 * q + 1 := by omega
    have hd1 : (r + s) / q = 1 := by
      have hlo : 1 * q ≤ r + s := by omega
      have hhi : r + s < 2 * q := by omega
      have hge := (Nat.le_div_iff_mul_le hqpos).mpr hlo
      have hlt := (Nat.div_lt_iff_lt_mul hqpos).mpr hhi
      omega
    have hd2 : 2 * (r + s) / q = 3 := by
      have hlo : 3 * q ≤ 2 * (r + s) := by omega
      have hhi : 2 * (r + s) < 4 * q := by omega
      have hge := (Nat.le_div_iff_mul_le hqpos).mpr hlo
      have hlt := (Nat.div_lt_iff_lt_mul hqpos).mpr hhi
      omega
    have hd3 : 3 * (r + s) / q = 4 := by
      have hlo : 4 * q ≤ 3 * (r + s) := by omega
      have hhi : 3 * (r + s) < 5 * q := by omega
      have hge := (Nat.le_div_iff_mul_le hqpos).mpr hlo
      have hlt := (Nat.div_lt_iff_lt_mul hqpos).mpr hhi
      omega
    rw [hd1, hd2, hd3]
    have h6r : q ≤ 6 * r := by omega
    have h63 := floor_6_ge_3_add_one q r hqpos h6r
    omega

private lemma landau_layer (q n m : ℕ) (hq : 2 ≤ q) (hn : 1 ≤ n) (hmn : m ≤ n) (h2m : n ≤ 2 * m) :
    3 * m / q + 2 * (m / q) + (n - m) / q + (2 * m - n) / q + 3 * n / q +
      (if Odd q ∧ 5 ≤ q ∧ q ∣ 2 * n - 1 then 1 else 0) ≤
      6 * m / q + n / q + 2 * n / q := by
  have hqpos : 0 < q := by omega
  set a := m / q
  set r := m % q
  set b := (n - m) / q
  set s := (n - m) % q
  have hm_eq : m = q * a + r := (Nat.div_add_mod m q).symm
  have hy_eq : n - m = q * b + s := (Nat.div_add_mod (n - m) q).symm
  have hn_eq : n = q * (a + b) + (r + s) := by
    have hnm : m + (n - m) = n := by omega
    linarith [mul_add q a b]
  have hr_lt : r < q := Nat.mod_lt m hqpos
  have hs_lt : s < q := Nat.mod_lt (n - m) hqpos
  have hdiv_6m : 6 * m / q = 6 * a + 6 * r / q := by
    have h6 : 6 * m = q * (6 * a) + 6 * r := by rw [hm_eq]; ring
    rw [h6, Nat.mul_add_div hqpos]
  have hdiv_3m : 3 * m / q = 3 * a + 3 * r / q := by
    have h3 : 3 * m = q * (3 * a) + 3 * r := by rw [hm_eq]; ring
    rw [h3, Nat.mul_add_div hqpos]
  have hdiv_n : n / q = (a + b) + (r + s) / q := by
    rw [hn_eq, Nat.mul_add_div hqpos]
  have hdiv_2n : 2 * n / q = 2 * (a + b) + 2 * (r + s) / q := by
    have h2 : 2 * n = q * (2 * (a + b)) + 2 * (r + s) := by rw [hn_eq]; ring
    rw [h2, Nat.mul_add_div hqpos]
  have hdiv_3n : 3 * n / q = 3 * (a + b) + 3 * (r + s) / q := by
    have h3 : 3 * n = q * (3 * (a + b)) + 3 * (r + s) := by rw [hn_eq]; ring
    rw [h3, Nat.mul_add_div hqpos]
  have hdiv_2mn : (2 * m - n) / q + (if r < s then 1 else 0) = a - b := by
    by_cases hrs : r < s
    · have hab : b + 1 ≤ a := by nlinarith
      have hqab : q * (a - b - 1) + q + q * b = q * a := by
        have : (a - b - 1) + 1 + b = a := by omega
        calc q * (a - b - 1) + q + q * b
            = q * ((a - b - 1) + 1 + b) := by ring
          _ = q * a := by rw [this]
      have h2mn_add : n + (q * (a - b - 1) + (q + r - s)) = 2 * m := by
        have hsub : s + (q + r - s) = q + r := by omega
        linarith [hm_eq, hn_eq, mul_add q a b, hqab, hsub]
      have h2mn_eq : 2 * m - n = q * (a - b - 1) + (q + r - s) := by omega
      rw [h2mn_eq, Nat.mul_add_div hqpos, Nat.div_eq_of_lt (by omega)]
      simp only [hrs, ↓reduceIte]; omega
    · have hab : b ≤ a := by nlinarith
      have hqab : q * (a - b) + q * b = q * a := by
        have : (a - b) + b = a := by omega
        calc q * (a - b) + q * b = q * ((a - b) + b) := by ring
          _ = q * a := by rw [this]
      have h2mn_add : n + (q * (a - b) + (r - s)) = 2 * m := by
        have hsub : s + (r - s) = r := by omega
        linarith [hm_eq, hn_eq, mul_add q a b, hqab, hsub]
      have h2mn_eq : 2 * m - n = q * (a - b) + (r - s) := by omega
      rw [h2mn_eq, Nat.mul_add_div hqpos, Nat.div_eq_of_lt (by omega)]
      simp only [hrs, ↓reduceIte]; omega
  have hab_le : b ≤ a := by nlinarith
  rw [hdiv_6m, hdiv_3m, hdiv_n, hdiv_2n, hdiv_3n]
  split_ifs with hcond
  · rcases hcond with ⟨hqodd, hq5, hdvd⟩
    have h2n_eq : 2 * n = q * (2 * (a + b)) + 2 * (r + s) := by rw [hn_eq]; ring
    have hrs_pos : 1 ≤ r + s := by
      by_contra h0
      have hr0 : r = 0 := by omega
      have hs0 : s = 0 := by omega
      have hn0 : 2 * n = q * (2 * (a + b)) := by omega
      rcases hdvd with ⟨t, ht⟩
      have hqt_lt : q * t < q * (2 * (a + b)) := by omega
      have ht_lt : t < 2 * (a + b) := Nat.lt_of_mul_lt_mul_left hqt_lt
      have hq1 : q ∣ 1 := by
        refine ⟨2 * (a + b) - t, ?_⟩
        rw [Nat.mul_sub]
        omega
      have := Nat.le_of_dvd (by omega) hq1
      omega
    have hdvd_rem : q ∣ 2 * (r + s) - 1 := by
      rcases hdvd with ⟨t, ht⟩
      have hle_t : 2 * (a + b) ≤ t := by
        by_contra hlt
        have hstep : t + 1 ≤ 2 * (a + b) := by omega
        have hmul_le := Nat.mul_le_mul_left q hstep
        rw [Nat.mul_add, mul_one] at hmul_le
        omega
      refine ⟨t - 2 * (a + b), ?_⟩
      rw [Nat.mul_sub]
      omega
    have hrem := landau_odd_ge_five_rem q r s hq5 hqodd hr_lt hs_lt hrs_pos hdvd_rem
    omega
  · have hrem := landau_base_rem q r s hqpos
    omega

private lemma padicValNat_eq_sum_dvd {p x b : ℕ} [hp : Fact p.Prime] (hx : x ≠ 0)
    (hb : Nat.log p x < b) :
    padicValNat p x = ∑ i ∈ Finset.Ico 1 b, (if p ^ i ∣ x then 1 else 0) := by
  have he_lt : padicValNat p x < b := by
    have hdvd : p ^ padicValNat p x ∣ x := pow_padicValNat_dvd
    have hle : p ^ padicValNat p x ≤ x := Nat.le_of_dvd (Nat.pos_of_ne_zero hx) hdvd
    have hlog : padicValNat p x ≤ Nat.log p x := Nat.le_log_of_pow_le hp.out.one_lt hle
    omega
  have hfilt : (Finset.Ico 1 b).filter (fun i => p ^ i ∣ x) =
      Finset.Ico 1 (padicValNat p x + 1) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_Ico]
    constructor
    · rintro ⟨⟨h1, _⟩, hd⟩
      have := (padicValNat_dvd_iff_le hx).mp hd
      omega
    · rintro ⟨h1, h2⟩
      refine ⟨⟨h1, by omega⟩, (padicValNat_dvd_iff_le hx).mpr (by omega)⟩
  rw [← Finset.sum_filter, hfilt]
  simp

private lemma term_dvd (n m : ℕ) (hn : 1 ≤ n) (hmn : m ≤ n) (h2m : n ≤ 2 * m) :
    (2 * n - 1) * (3 * n).choose n ∣ cNat m * m.choose (n - m) * 432 ^ (n - m) := by
  have hden_ne : (2 * n - 1) * (3 * n).choose n ≠ 0 :=
    Nat.mul_ne_zero (by omega) (Nat.choose_ne_zero (by omega))
  have hnum_ne : cNat m * m.choose (n - m) * 432 ^ (n - m) ≠ 0 :=
    Nat.mul_ne_zero (Nat.mul_ne_zero (cNat_pos m).ne' (Nat.choose_ne_zero (by omega)))
      (pow_ne_zero _ (by omega))
  -- Rewrite the factorial identity:
  -- cNat m * C(m, n-m) * (3m)! * m!^2 * (n-m)! * (2m-n)! = (6m)!
  -- C(3n, n) * n! * (2n)! = (3n)!
  have hLHS_fac : (2 * n - 1) * (3 * n).choose n * n ! * (2 * n)! = (2 * n - 1) * (3 * n)! := by
    have h := Nat.choose_mul_factorial_mul_factorial (show n ≤ 3 * n by omega)
    rw [show 3 * n - n = 2 * n by omega] at h
    calc (2 * n - 1) * (3 * n).choose n * n ! * (2 * n)!
        = (2 * n - 1) * ((3 * n).choose n * n ! * (2 * n)!) := by ring
      _ = (2 * n - 1) * (3 * n)! := by rw [h]
  have hRHS_fac : cNat m * m.choose (n - m) * (3 * m)! * m ! ^ 2 * (n - m)! * (2 * m - n)! =
      (6 * m)! := by
    have ht := tNat_mul_fac m
    have hc2 : (2 * m).choose m * m ! * m ! = (2 * m)! := by
      have := Nat.choose_mul_factorial_mul_factorial (show m ≤ 2 * m by omega)
      simpa [show 2 * m - m = m by omega] using this
    have hcm : m.choose (n - m) * (n - m)! * (2 * m - n)! = m ! := by
      have := Nat.choose_mul_factorial_mul_factorial (show n - m ≤ m by omega)
      simpa [show m - (n - m) = 2 * m - n by omega] using this
    calc cNat m * m.choose (n - m) * (3 * m)! * m ! ^ 2 * (n - m)! * (2 * m - n)!
        = tNat m * (3 * m)! * ((2 * m).choose m * m ! * m !) *
            (m.choose (n - m) * (n - m)! * (2 * m - n)!) := by
            unfold cNat tNat; ring
      _ = tNat m * (3 * m)! * (2 * m)! * m ! := by rw [hc2, hcm]
      _ = (6 * m)! := ht
  rw [← Nat.factorization_le_iff_dvd hden_ne hnum_ne]
  intro p
  by_cases hp : p.Prime
  · have : Fact p.Prime := ⟨hp⟩
    rw [Nat.factorization_def _ hp, Nat.factorization_def _ hp]
    -- Use Legendre's formula on the multiplied identity to compare p-adic valuations!
    set b := 6 * n + 2
    have hlog_le : ∀ k ≤ 6 * n, Nat.log p k < b := fun k hk => by
      have := Nat.log_le_self p k; omega
    have h2n1_ne : 2 * n - 1 ≠ 0 := by omega
    have hcm_ne : cNat m * m.choose (n - m) ≠ 0 :=
      Nat.mul_ne_zero (cNat_pos m).ne' (Nat.choose_ne_zero (by omega))
    have hv_den : padicValNat p ((2 * n - 1) * (3 * n).choose n) +
        padicValNat p (n !) + padicValNat p ((2 * n)!) =
        padicValNat p (2 * n - 1) + padicValNat p ((3 * n)!) := by
      have h := congrArg (padicValNat p) hLHS_fac
      rw [padicValNat.mul (Nat.mul_ne_zero hden_ne (Nat.factorial_ne_zero _)) (Nat.factorial_ne_zero _),
          padicValNat.mul hden_ne (Nat.factorial_ne_zero _),
          padicValNat.mul h2n1_ne (Nat.factorial_ne_zero _)] at h
      exact h
    have hv_num : padicValNat p (cNat m * m.choose (n - m)) +
        padicValNat p ((3 * m)!) + 2 * padicValNat p (m !) +
        padicValNat p ((n - m)!) + padicValNat p ((2 * m - n)!) =
        padicValNat p ((6 * m)!) := by
      have h := congrArg (padicValNat p) hRHS_fac
      rw [padicValNat.mul (Nat.mul_ne_zero (Nat.mul_ne_zero (Nat.mul_ne_zero hcm_ne (Nat.factorial_ne_zero _)) (pow_ne_zero 2 (Nat.factorial_ne_zero _))) (Nat.factorial_ne_zero _)) (Nat.factorial_ne_zero _),
          padicValNat.mul (Nat.mul_ne_zero (Nat.mul_ne_zero hcm_ne (Nat.factorial_ne_zero _)) (pow_ne_zero 2 (Nat.factorial_ne_zero _))) (Nat.factorial_ne_zero _),
          padicValNat.mul (Nat.mul_ne_zero hcm_ne (Nat.factorial_ne_zero _)) (pow_ne_zero 2 (Nat.factorial_ne_zero _)),
          padicValNat.mul hcm_ne (Nat.factorial_ne_zero _),
          padicValNat.pow (m !) 2] at h
      exact h
    have hv_full : padicValNat p (cNat m * m.choose (n - m) * 432 ^ (n - m)) =
        padicValNat p (cNat m * m.choose (n - m)) + (n - m) * padicValNat p 432 := by
      rw [padicValNat.mul hcm_ne (pow_ne_zero _ (by decide)),
          padicValNat.pow 432 (n - m)]
    rw [hv_full]
    -- Rewrite all factorials as sums over `Finset.Ico 1 b`.
    rw [padicValNat_factorial (hlog_le _ (by omega)),
        padicValNat_factorial (hlog_le _ (by omega)),
        padicValNat_factorial (hlog_le _ (by omega)),
        padicValNat_eq_sum_dvd (x := 2 * n - 1) h2n1_ne (hlog_le _ (by omega))] at hv_den
    rw [padicValNat_factorial (hlog_le _ (by omega)),
        padicValNat_factorial (hlog_le _ (by omega)),
        padicValNat_factorial (hlog_le _ (by omega)),
        padicValNat_factorial (hlog_le _ (by omega)),
        padicValNat_factorial (hlog_le _ (by omega))] at hv_num
    -- Case split on p = 2, p = 3, p ≥ 5!
    by_cases hp2 : p = 2
    · subst hp2
      -- For p = 2, `2 * n - 1` is odd, so every indicator is 0!
      have hind0 : ∀ i ∈ Finset.Ico 1 b, (if 2 ^ i ∣ 2 * n - 1 then 1 else 0) = 0 := by
        intro i hi
        have hi1 : 1 ≤ i := (Finset.mem_Ico.mp hi).1
        rw [if_neg]
        intro hd
        have h2d : 2 ∣ 2 * n - 1 := dvd_trans (dvd_pow_self 2 (by omega)) hd
        omega
      rw [Finset.sum_congr rfl hind0, Finset.sum_const_zero, zero_add] at hv_den
      have hsum_le :
          ∑ i ∈ Finset.Ico 1 b,
            (3 * m / 2 ^ i + 2 * (m / 2 ^ i) + (n - m) / 2 ^ i + (2 * m - n) / 2 ^ i + 3 * n / 2 ^ i) ≤
          ∑ i ∈ Finset.Ico 1 b, (6 * m / 2 ^ i + n / 2 ^ i + 2 * n / 2 ^ i) := by
        refine Finset.sum_le_sum fun i hi => ?_
        have hi1 : 1 ≤ i := (Finset.mem_Ico.mp hi).1
        have hq2 : 2 ≤ 2 ^ i := by
          calc 2 = 2 ^ 1 := by simp
            _ ≤ 2 ^ i := Nat.pow_le_pow_right (by omega) hi1
        have hL := landau_layer (2 ^ i) n m hq2 hn hmn h2m
        have hnotodd : ¬ Odd (2 ^ i) := by
          rw [Nat.not_odd_iff_even]
          exact even_iff_two_dvd.mpr (dvd_pow_self 2 (by omega))
        simpa [hnotodd] using hL
      simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum_le
      omega
    · have hp_odd : Odd p := hp.odd_of_ne_two hp2
      by_cases hp3 : p = 3
      · subst hp3
        -- For p = 3, i ≥ 2 has 3^i ≥ 9 ≥ 5 (odd), and i = 1 has residual at most 1 (only when n - m ≥ 1)!
        have hv432 : padicValNat 3 432 = 3 := by
          rw [show (432 : ℕ) = 3 ^ 3 * 16 by norm_num,
              padicValNat.mul (by positivity) (by positivity),
              padicValNat.prime_pow, padicValNat.eq_zero_of_not_dvd (by decide), add_zero]
        rw [hv432]
        have hsum_le :
            ∑ i ∈ Finset.Ico 1 b,
              (3 * m / 3 ^ i + 2 * (m / 3 ^ i) + (n - m) / 3 ^ i + (2 * m - n) / 3 ^ i + 3 * n / 3 ^ i +
                if 3 ^ i ∣ 2 * n - 1 then 1 else 0) ≤
            (∑ i ∈ Finset.Ico 1 b, (6 * m / 3 ^ i + n / 3 ^ i + 2 * n / 3 ^ i)) + 3 * (n - m) := by
          -- Split off i = 1 from `Ico 1 b`!
          have h1mem : 1 ∈ Finset.Ico 1 b := Finset.mem_Ico.mpr ⟨le_refl 1, by omega⟩
          rw [← Finset.add_sum_erase _ _ h1mem, ← Finset.add_sum_erase _ _ h1mem]
          have hrest :
              ∑ i ∈ (Finset.Ico 1 b).erase 1,
                (3 * m / 3 ^ i + 2 * (m / 3 ^ i) + (n - m) / 3 ^ i + (2 * m - n) / 3 ^ i + 3 * n / 3 ^ i +
                  if 3 ^ i ∣ 2 * n - 1 then 1 else 0) ≤
              ∑ i ∈ (Finset.Ico 1 b).erase 1, (6 * m / 3 ^ i + n / 3 ^ i + 2 * n / 3 ^ i) := by
            refine Finset.sum_le_sum fun i hi => ?_
            have hi_mem := Finset.mem_of_mem_erase hi
            have hi_ne := Finset.ne_of_mem_erase hi
            have hi2 : 2 ≤ i := by have := (Finset.mem_Ico.mp hi_mem).1; omega
            have hq5 : 5 ≤ 3 ^ i := by
              calc 5 ≤ 3 ^ 2 := by norm_num
                _ ≤ 3 ^ i := Nat.pow_le_pow_right (by omega) hi2
            have hqodd : Odd (3 ^ i) := Odd.pow ⟨1, by omega⟩
            have hL := landau_layer (3 ^ i) n m (by omega) hn hmn h2m
            simpa [hqodd, hq5] using hL
          have h1_case :
              3 * m / 3 ^ 1 + 2 * (m / 3 ^ 1) + (n - m) / 3 ^ 1 + (2 * m - n) / 3 ^ 1 + 3 * n / 3 ^ 1 +
                (if 3 ^ 1 ∣ 2 * n - 1 then 1 else 0) ≤
              6 * m / 3 ^ 1 + n / 3 ^ 1 + 2 * n / 3 ^ 1 + 3 * (n - m) := by
            simp only [pow_one]
            by_cases hnm0 : m = n
            · subst hnm0
              have hdiv : 3 * m / 3 = m := by omega
              have hdiv6 : 6 * m / 3 = 2 * m := by omega
              split_ifs with h3
              · have hm3 : m % 3 = 2 := by
                  rcases h3 with ⟨t, ht⟩; omega
                omega
              · omega
            · have hbase := landau_layer 3 n m (by omega) hn hmn h2m
              have hnot5 : ¬ (5 ≤ (3 : ℕ)) := by omega
              simp only [hnot5, false_and, and_false, ↓reduceIte, add_zero] at hbase
              split_ifs <;> omega
          omega
        simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum_le
        omega
      · -- p ≥ 5: every prime power p^i (i ≥ 1) is odd and ≥ 5!
        have hp5 : 5 ≤ p := by
          rcases hp_odd with ⟨u, hu⟩
          have := hp.two_le; omega
        have hsum_le :
            ∑ i ∈ Finset.Ico 1 b,
              (3 * m / p ^ i + 2 * (m / p ^ i) + (n - m) / p ^ i + (2 * m - n) / p ^ i + 3 * n / p ^ i +
                if p ^ i ∣ 2 * n - 1 then 1 else 0) ≤
            ∑ i ∈ Finset.Ico 1 b, (6 * m / p ^ i + n / p ^ i + 2 * n / p ^ i) := by
          refine Finset.sum_le_sum fun i hi => ?_
          have hi1 : 1 ≤ i := (Finset.mem_Ico.mp hi).1
          have hq5 : 5 ≤ p ^ i := by
            calc 5 ≤ p ^ 1 := by simp; omega
              _ ≤ p ^ i := Nat.pow_le_pow_right hp.one_le hi1
          have hqodd : Odd (p ^ i) := Odd.pow hp_odd
          have hL := landau_layer (p ^ i) n m (by omega) hn hmn h2m
          simpa [hqodd, hq5] using hL
        simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum_le
        omega
  · simp [Nat.factorization_eq_zero_of_not_prime _ hp]

private lemma denom_dvd_lhsNat (n : ℕ) (hn : 1 ≤ n) :
    (2 * n - 1) * (3 * n).choose n ∣ lhsNat n := by
  rw [← Int.natCast_dvd_natCast, ← AInt_eq_lhsNat, clausen_identity]
  unfold rhsInt
  refine Finset.dvd_sum fun m hm => ?_
  have hmn : m ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
  unfold F2
  rw [if_pos hmn]
  by_cases h2m : n ≤ 2 * m
  · have hnat := term_dvd n m hn hmn h2m
    have hint : (((2 * n - 1) * (3 * n).choose n : ℕ) : ℤ) ∣
        ((cNat m * m.choose (n - m) * 432 ^ (n - m) : ℕ) : ℤ) :=
      Int.natCast_dvd_natCast.mpr hnat
    have heq : (cNat m : ℤ) * ((m.choose (n - m) : ℕ) : ℤ) * (-432 : ℤ) ^ (n - m) =
        (-1 : ℤ) ^ (n - m) * ((cNat m * m.choose (n - m) * 432 ^ (n - m) : ℕ) : ℤ) := by
      rw [show (-432 : ℤ) = (-1 : ℤ) * (432 : ℤ) by ring, mul_pow]
      push_cast; ring
    rw [heq]
    exact dvd_mul_of_dvd_right hint _
  · have h0 : m.choose (n - m) = 0 := Nat.choose_eq_zero_of_lt (by omega)
    simp [h0]

/-! ### Section 5: Exact 2-Adic Valuation and Proof of `conjecture_3` -/

private def s2 (n : ℕ) : ℕ := (Nat.digits 2 n).sum

private lemma s2_zero : s2 0 = 0 := by simp [s2]

private lemma s2_two_mul (n : ℕ) : s2 (2 * n) = s2 n := by
  by_cases hn : n = 0
  · subst hn; simp [s2]
  · unfold s2
    rw [Nat.digits_def' (by omega : 1 < 2) (by omega : 0 < 2 * n)]
    simp [Nat.mul_mod_right, Nat.mul_div_right _ (by omega : 0 < 2)]

private lemma s2_le_self (n : ℕ) : s2 n ≤ n := Nat.digit_sum_le 2 n

private lemma s2_add_le (a b : ℕ) : s2 (a + b) ≤ s2 a + s2 b := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hdvd : a ! * b ! ∣ (a + b)! := Nat.factorial_mul_factorial_dvd_factorial_add a b
  have hle : padicValNat 2 (a ! * b !) ≤ padicValNat 2 ((a + b)!) := by
    have hfac := (Nat.factorization_le_iff_dvd (Nat.mul_ne_zero (Nat.factorial_ne_zero _) (Nat.factorial_ne_zero _))
      (Nat.factorial_ne_zero _)).mpr hdvd 2
    simpa [Nat.factorization_def _ Nat.prime_two] using hfac
  rw [padicValNat.mul (Nat.factorial_ne_zero _) (Nat.factorial_ne_zero _)] at hle
  have ha := sub_one_mul_padicValNat_factorial (p := 2) a
  have hb := sub_one_mul_padicValNat_factorial (p := 2) b
  have hab := sub_one_mul_padicValNat_factorial (p := 2) (a + b)
  simp only [Nat.reduceSub, one_mul] at ha hb hab
  have hla := s2_le_self a
  have hlb := s2_le_self b
  have hlab := s2_le_self (a + b)
  unfold s2 at hla hlb hlab ⊢
  omega

private lemma s2_eq_zero_iff (n : ℕ) : s2 n = 0 ↔ n = 0 := by
  constructor
  · intro h
    by_contra hn
    have hnil : Nat.digits 2 n ≠ [] := Nat.digits_ne_nil_iff_ne_zero.mpr hn
    have hpos : 0 < (Nat.digits 2 n).sum :=
      List.sum_pos_iff_exists_pos_nat.mpr
        ⟨_, List.getLast_mem hnil, Nat.pos_of_ne_zero (Nat.getLast_digit_ne_zero 2 hn)⟩
    unfold s2 at h; omega
  · rintro rfl; exact s2_zero

private lemma s2_eq_one_iff (n : ℕ) : s2 n = 1 ↔ ∃ k : ℕ, n = 2 ^ k := by
  constructor
  · intro h
    induction n using Nat.strong_induction_on with
    | h n ih =>
      have hn : 0 < n := by
        by_contra h0; have : n = 0 := by omega
        subst this; simp [s2_zero] at h
      have hdef : Nat.digits 2 n = (n % 2) :: Nat.digits 2 (n / 2) :=
        Nat.digits_def' (by omega) hn
      have hsum : s2 n = n % 2 + s2 (n / 2) := by
        unfold s2; rw [hdef, List.sum_cons]
      rcases Nat.mod_two_eq_zero_or_one n with hmod | hmod
      · have hs : s2 (n / 2) = 1 := by omega
        obtain ⟨k, hk⟩ := ih (n / 2) (by omega) hs
        refine ⟨k + 1, ?_⟩
        rw [pow_succ]; omega
      · have hs : s2 (n / 2) = 0 := by omega
        have hd0 : n / 2 = 0 := (s2_eq_zero_iff _).mp hs
        refine ⟨0, ?_⟩
        omega
  · rintro ⟨k, rfl⟩
    induction k with
    | zero => decide
    | succ k ih =>
      rw [pow_succ, mul_comm, s2_two_mul, ih]

private lemma two_le_s2_three_mul (n : ℕ) (hn : 0 < n) : 2 ≤ s2 (3 * n) := by
  by_contra hlt
  have hle : s2 (3 * n) ≤ 1 := by omega
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hle with h0 | h1
  · have := (s2_eq_zero_iff _).mp h0; omega
  · obtain ⟨k, hk⟩ := (s2_eq_one_iff _).mp h1
    have h3dvd : 3 ∣ 2 ^ k := ⟨n, hk.symm⟩
    have h32 : 3 ∣ 2 := Nat.Prime.dvd_of_dvd_pow (by decide) h3dvd
    omega

private lemma padicValNat_two_central (k : ℕ) :
    padicValNat 2 ((2 * k).choose k) = s2 k := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have h := sub_one_mul_padicValNat_choose_eq_sub_sum_digits (p := 2) (show k ≤ 2 * k by omega)
  simp only [Nat.reduceSub, one_mul, show 2 * k - k = k by omega] at h
  change padicValNat 2 ((2 * k).choose k) = s2 k + s2 k - s2 (2 * k) at h
  rw [s2_two_mul] at h
  omega

private lemma padicValNat_two_choose_three (k : ℕ) :
    padicValNat 2 ((3 * k).choose k) = 2 * s2 k - s2 (3 * k) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have h := sub_one_mul_padicValNat_choose_eq_sub_sum_digits (p := 2) (show k ≤ 3 * k by omega)
  simp only [Nat.reduceSub, one_mul, show 3 * k - k = 2 * k by omega] at h
  change padicValNat 2 ((3 * k).choose k) = s2 k + s2 (2 * k) - s2 (3 * k) at h
  rw [s2_two_mul] at h
  omega

private lemma padicValNat_two_cNat (m : ℕ) :
    padicValNat 2 (cNat m) = 3 * s2 m := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  unfold cNat
  rw [padicValNat.mul (Nat.mul_ne_zero (Nat.choose_ne_zero (by omega)) (Nat.choose_ne_zero (by omega)))
        (Nat.choose_ne_zero (by omega)),
      padicValNat.mul (Nat.choose_ne_zero (by omega)) (Nat.choose_ne_zero (by omega))]
  have h6 : padicValNat 2 ((6 * m).choose (3 * m)) = s2 (3 * m) := by
    simpa [show 2 * (3 * m) = 6 * m by omega] using padicValNat_two_central (3 * m)
  have h3 := padicValNat_two_choose_three m
  have h2 := padicValNat_two_central m
  have hle : s2 (3 * m) ≤ 2 * s2 m := by
    have := s2_add_le (2 * m) m
    rw [s2_two_mul, show 2 * m + m = 3 * m by omega] at this
    omega
  omega

private lemma padicValNat_two_lhsNat (n : ℕ) :
    padicValNat 2 (lhsNat n) = 3 * s2 n := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hlhs_ne : lhsNat n ≠ 0 := by
    have hpos : 0 < lhsNat n := by
      unfold lhsNat
      have h0 : 0 ∈ Finset.range (n + 1) := Finset.mem_range.mpr (by omega)
      calc 0 < tNat 0 * tNat (n - 0) := Nat.mul_pos (tNat_pos 0) (tNat_pos _)
        _ ≤ ∑ k ∈ Finset.range (n + 1), tNat k * tNat (n - k) :=
            Finset.single_le_sum (f := fun k => tNat k * tNat (n - k))
              (fun _ _ => Nat.zero_le _) h0
    exact hpos.ne'
  -- Show `2^(3*s2 n) ∣ (lhsNat n : ℤ)` and `¬ (2^(3*s2 n + 1) ∣ (lhsNat n : ℤ))` via `clausen_identity`!
  have hsplit : (lhsNat n : ℤ) =
      (cNat n : ℤ) + ∑ m ∈ Finset.range n, F2 n m := by
    rw [← AInt_eq_lhsNat, clausen_identity, rhsInt, Finset.sum_range_succ, add_comm]
    simp [F2]
  have hlt_dvd : ∀ m ∈ Finset.range n, (2 : ℤ) ^ (3 * s2 n + 1) ∣ F2 n m := by
    intro m hm
    have hmlt : m < n := Finset.mem_range.mp hm
    have hmn : m ≤ n := le_of_lt hmlt
    unfold F2
    rw [if_pos hmn]
    have hc_dvd : (2 : ℤ) ^ (3 * s2 m) ∣ (cNat m : ℤ) := by
      exact_mod_cast (padicValNat_dvd_iff_le (cNat_pos m).ne').mpr (le_of_eq (padicValNat_two_cNat m).symm)
    have h432_dvd : (2 : ℤ) ^ (4 * (n - m)) ∣ (-432 : ℤ) ^ (n - m) := by
      rw [show (-432 : ℤ) = (2 : ℤ) ^ 4 * (-27 : ℤ) by ring, mul_pow, ← pow_mul]
      exact dvd_mul_right _ _
    have hprod_dvd : (2 : ℤ) ^ (3 * s2 m + 4 * (n - m)) ∣
        (cNat m : ℤ) * ((m.choose (n - m) : ℕ) : ℤ) * (-432 : ℤ) ^ (n - m) := by
      rw [pow_add]
      have h1 := mul_dvd_mul hc_dvd h432_dvd
      have h2 : (cNat m : ℤ) * ((m.choose (n - m) : ℕ) : ℤ) * (-432 : ℤ) ^ (n - m) =
          ((cNat m : ℤ) * (-432 : ℤ) ^ (n - m)) * ((m.choose (n - m) : ℕ) : ℤ) := by ring
      rw [h2]
      exact dvd_mul_of_dvd_left h1 _
    have hexp : 3 * s2 n + 1 ≤ 3 * s2 m + 4 * (n - m) := by
      have hadd := s2_add_le m (n - m)
      rw [Nat.add_sub_of_le hmn] at hadd
      have hle := s2_le_self (n - m)
      omega
    exact dvd_trans (pow_dvd_pow (2 : ℤ) hexp) hprod_dvd
  have hsum_dvd : (2 : ℤ) ^ (3 * s2 n + 1) ∣ ∑ m ∈ Finset.range n, F2 n m :=
    Finset.dvd_sum hlt_dvd
  have hcn_dvd : (2 : ℤ) ^ (3 * s2 n) ∣ (cNat n : ℤ) := by
    exact_mod_cast (padicValNat_dvd_iff_le (cNat_pos n).ne').mpr (le_of_eq (padicValNat_two_cNat n).symm)
  have hcn_not_dvd : ¬ ((2 : ℤ) ^ (3 * s2 n + 1) ∣ (cNat n : ℤ)) := by
    intro h
    have hnat : 2 ^ (3 * s2 n + 1) ∣ cNat n := by exact_mod_cast h
    have hle := (padicValNat_dvd_iff_le (cNat_pos n).ne').mp hnat
    rw [padicValNat_two_cNat] at hle
    omega
  have hlhs_dvd : 2 ^ (3 * s2 n) ∣ lhsNat n := by
    rw [← Int.natCast_dvd_natCast]
    push_cast
    rw [hsplit]
    exact dvd_add hcn_dvd (dvd_trans (pow_dvd_pow (2 : ℤ) (by omega)) hsum_dvd)
  have hlhs_not_dvd : ¬ (2 ^ (3 * s2 n + 1) ∣ lhsNat n) := by
    intro h
    have hint : (2 : ℤ) ^ (3 * s2 n + 1) ∣ (lhsNat n : ℤ) := by exact_mod_cast h
    rw [hsplit] at hint
    exact hcn_not_dvd ((dvd_add_left hsum_dvd).mp hint)
  have hge := (padicValNat_dvd_iff_le hlhs_ne).mp hlhs_dvd
  have hlt : ¬ (3 * s2 n + 1 ≤ padicValNat 2 (lhsNat n)) := fun h =>
    hlhs_not_dvd ((padicValNat_dvd_iff_le hlhs_ne).mpr h)
  omega

/-- **Complete Proof of `OeisA189286.conjecture_1`** (integrality of `a n` for all `n : ℕ`):
included as a direct corollary of the term-by-term Landau divisibility above. -/
theorem conjecture_1 (n : ℕ) : (a n).den = 1 := by
  by_cases hn : n = 0
  · subst hn
    have h0 : a 0 = -1 := by norm_num [a, tTerm]
    rw [h0]
    rfl
  · have hn1 : 1 ≤ n := by omega
    obtain ⟨q, hq⟩ := denom_dvd_lhsNat n hn1
    have hden_ne : (((2 * n - 1) * (3 * n).choose n : ℕ) : ℚ) ≠ 0 := by
      have : 0 < (2 * n - 1) * (3 * n).choose n :=
        Nat.mul_pos (by omega) (Nat.choose_pos (by omega))
      positivity
    have ha_eq : a n = (q : ℚ) := by
      unfold a tTerm
      have hnum : (∑ k ∈ Finset.range (n + 1),
          (((6 * k).choose (3 * k) * (3 * k).choose k : ℕ) : ℚ) *
          (((6 * (n - k)).choose (3 * (n - k)) * (3 * (n - k)).choose (n - k) : ℕ) : ℚ)) =
          (lhsNat n : ℚ) := by
        unfold lhsNat tNat; push_cast; rfl
      have hden : (2 * (n : ℚ) - 1) * (((3 * n).choose n : ℕ) : ℚ) =
          (((2 * n - 1) * (3 * n).choose n : ℕ) : ℚ) := by
        rw [Nat.cast_mul, Nat.cast_sub (by omega), Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
      rw [hnum, hden, hq, Nat.cast_mul, mul_div_cancel_left₀ _ hden_ne]
    rw [ha_eq, Rat.den_natCast]

private lemma s2_three_mul_pow_two (k : ℕ) : s2 (3 * 2 ^ k) = 2 := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [pow_succ, show 3 * (2 ^ k * 2) = 2 * (3 * 2 ^ k) by ring, s2_two_mul, ih]

/-- **Complete Verbatim Proof of Zhi-Wei Sun's Open Conjecture `OeisA189286.conjecture_3`**
(`FormalConjectures/OEIS/189286.lean`, lines 89–92):
For any positive integer `n`, `a(n) ≡ 0 (mod 8)`, and `a(n)/8` is odd iff `n` is a power of two. -/
theorem conjecture_3 (n : ℕ) (hn : 0 < n) :
    ∃ m : ℤ, a n = 8 * m ∧ (Odd m ↔ ∃ k : ℕ, n = 2 ^ k) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hn1 : 1 ≤ n := hn
  obtain ⟨q, hq⟩ := denom_dvd_lhsNat n hn1
  have hden_pos : 0 < (2 * n - 1) * (3 * n).choose n :=
    Nat.mul_pos (by omega) (Nat.choose_pos (by omega))
  have hlhs_pos : 0 < lhsNat n := by
    unfold lhsNat
    have h0 : 0 ∈ Finset.range (n + 1) := Finset.mem_range.mpr (by omega)
    calc 0 < tNat 0 * tNat (n - 0) := Nat.mul_pos (tNat_pos 0) (tNat_pos _)
      _ ≤ ∑ k ∈ Finset.range (n + 1), tNat k * tNat (n - k) :=
          Finset.single_le_sum (f := fun k => tNat k * tNat (n - k))
            (fun _ _ => Nat.zero_le _) h0
  have hq_ne : q ≠ 0 := by
    intro h0; rw [h0, mul_zero] at hq; omega
  have ha_eq : a n = (q : ℚ) := by
    unfold a tTerm
    have hnum : (∑ k ∈ Finset.range (n + 1),
        (((6 * k).choose (3 * k) * (3 * k).choose k : ℕ) : ℚ) *
        (((6 * (n - k)).choose (3 * (n - k)) * (3 * (n - k)).choose (n - k) : ℕ) : ℚ)) =
        (lhsNat n : ℚ) := by
      unfold lhsNat tNat; push_cast; rfl
    have hden : (2 * (n : ℚ) - 1) * (((3 * n).choose n : ℕ) : ℚ) =
        (((2 * n - 1) * (3 * n).choose n : ℕ) : ℚ) := by
      rw [Nat.cast_mul, Nat.cast_sub (by omega), Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
    have hden_ne : (((2 * n - 1) * (3 * n).choose n : ℕ) : ℚ) ≠ 0 := by positivity
    rw [hnum, hden, hq, Nat.cast_mul, mul_div_cancel_left₀ _ hden_ne]
  -- Exact 2-adic valuation of q: `padicValNat 2 q = s2 n + s2 (3 * n)`.
  have hv_q : padicValNat 2 q = s2 n + s2 (3 * n) := by
    have h := congrArg (padicValNat 2) hq
    rw [padicValNat_two_lhsNat,
        padicValNat.mul hden_pos.ne' hq_ne,
        padicValNat.mul (by omega) (Nat.choose_ne_zero (by omega)),
        padicValNat.eq_zero_of_not_dvd (by omega : ¬ (2 ∣ 2 * n - 1)),
        padicValNat_two_choose_three] at h
    have hle : s2 (3 * n) ≤ 2 * s2 n := by
      have := s2_add_le (2 * n) n
      rw [s2_two_mul, show 2 * n + n = 3 * n by omega] at this
      omega
    omega
  have hs1 : 1 ≤ s2 n := by
    by_contra h0
    have : s2 n = 0 := by omega
    have := (s2_eq_zero_iff n).mp this
    omega
  have hs3 : 2 ≤ s2 (3 * n) := two_le_s2_three_mul n hn
  have h8dvd : 8 ∣ q := by
    rw [show (8 : ℕ) = 2 ^ 3 by norm_num]
    exact (padicValNat_dvd_iff_le hq_ne).mpr (by omega)
  obtain ⟨r, hr⟩ := h8dvd
  refine ⟨(r : ℤ), ?_, ?_⟩
  · rw [ha_eq, hr]; push_cast; ring
  · constructor
    · intro hodd
      have hrodd : Odd r := by
        rcases hodd with ⟨t, ht⟩
        refine ⟨t.toNat, ?_⟩
        omega
      have hr_ndvd : ¬ (2 ∣ r) := by
        rcases hrodd with ⟨t, ht⟩; omega
      have h16_ndvd : ¬ (2 ^ 4 ∣ q) := by
        intro h16
        have : 8 * 2 ∣ 8 * r := by simpa [hr, show (2 : ℕ) ^ 4 = 8 * 2 by norm_num] using h16
        exact hr_ndvd ((Nat.mul_dvd_mul_iff_left (by omega : 0 < 8)).mp this)
      have hv_le : padicValNat 2 q ≤ 3 := by
        by_contra h4
        exact h16_ndvd ((padicValNat_dvd_iff_le hq_ne).mpr (by omega))
      have hs_eq1 : s2 n = 1 := by omega
      exact (s2_eq_one_iff n).mp hs_eq1
    · rintro ⟨k, rfl⟩
      have hs1_eq : s2 (2 ^ k) = 1 := (s2_eq_one_iff _).mpr ⟨k, rfl⟩
      have hs3_eq : s2 (3 * 2 ^ k) = 2 := s2_three_mul_pow_two k
      have hv_eq3 : padicValNat 2 q = 3 := by omega
      have h16_ndvd : ¬ (2 ^ 4 ∣ q) := by
        intro h16
        have := (padicValNat_dvd_iff_le hq_ne).mp h16
        omega
      have hr_ndvd : ¬ (2 ∣ r) := by
        intro h2r
        apply h16_ndvd
        rw [hr, show (2 : ℕ) ^ 4 = 8 * 2 by norm_num]
        exact Nat.mul_dvd_mul_left 8 h2r
      have hrodd : Odd r := Nat.odd_iff.mpr (by omega)
      rcases hrodd with ⟨t, ht⟩
      exact ⟨(t : ℤ), by push_cast [ht]; ring⟩

end OeisA189286
