module

public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Data.Nat.Digits.Defs
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Order.Lattice.Nat
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.IntervalCases

/-!
# Algebraic Disproof of `OeisA86766.conjecture2` via `n = 1010`

Upstream target:
  `FormalConjectures/OEIS/86766.lean:163` (`formal-conjectures@9097e2f90e66d2f6244209cb1c07f7120d17ec53`)
  `theorem OeisA86766.conjecture2 (n : ℕ) (hn : 0 < n) (h : ∀ m : ℕ, n ≠ 10 ^ m) : a n ≠ 0`

Explicit 4-digit counterexample:
  `n = 1010` (4 digits, not a power of 10 since `10^3 = 1000 < 1010 < 10000 = 10^4`).
  For every `r ≥ 1`, the concatenated candidate `primeCandidate r = (1010 * ∑_{i<r} 10000^i) * 10 + 1`
  satisfies the exact algebraic factorization:
    `primeCandidate r = P r * Q r`
  where
    `P r = ∑_{i < 2*r + 1} 10^i = (10^(2r+1) - 1) / 9 ≥ 111 > 1`
    `Q r = 1 + 90 * ∑_{i < r} 100^i = (10^(2r+1) + 1) / 11 ≥ 91 > 1`.
  Hence `primeCandidate r` is composite for EVERY `r > 0`, so `{r | 0 < r ∧ (primeCandidate r).Prime} = ∅`
  and `a 1010 = sInf ∅ = 0`, contradicting `a 1010 ≠ 0`.

Standalone Lean 4.33.1 proof (`module` + targeted `public import`s, standard axioms only).
-/

@[expose] public section

namespace OeisA86766

/-- Sequence `a(n)` (verbatim from `FormalConjectures/OEIS/86766.lean`). -/
noncomputable def a (n : ℕ) : ℕ :=
  if n = 0 then 0
  else
    let ℓ : ℕ := (Nat.digits 10 n).length
    let M : ℕ := 10 ^ ℓ
    let repCatVal (r : ℕ) : ℕ := n * ∑ i ∈ Finset.range r, M ^ i
    let primeCandidate (r : ℕ) : ℕ := repCatVal r * 10 + 1
    sInf {r : ℕ | 0 < r ∧ (primeCandidate r).Prime}

private def P (r : ℕ) : ℕ := ∑ i ∈ Finset.range (2 * r + 1), 10 ^ i

private def Q (r : ℕ) : ℕ := 1 + 90 * ∑ i ∈ Finset.range r, 100 ^ i

private theorem nine_mul_P (r : ℕ) : 9 * P r + 1 = 10 ^ (2 * r + 1) := by
  induction r with
  | zero => decide
  | succ r ih =>
    have hsum : P (r + 1) = P r + 10 ^ (2 * r + 1) + 10 ^ (2 * r + 2) := by
      unfold P
      rw [show 2 * (r + 1) + 1 = (2 * r + 1 + 1) + 1 by omega]
      rw [Finset.sum_range_succ, Finset.sum_range_succ]
    rw [hsum]
    have hpow : 10 ^ (2 * (r + 1) + 1) = 100 * 10 ^ (2 * r + 1) := by
      rw [show 2 * (r + 1) + 1 = (2 * r + 1) + 2 by omega, pow_add]; ring
    have hpow2 : 10 ^ (2 * r + 2) = 10 * 10 ^ (2 * r + 1) := by
      rw [show 2 * r + 2 = (2 * r + 1) + 1 by omega, pow_add]; ring
    rw [hpow, hpow2]
    omega

private theorem eleven_mul_Q (r : ℕ) : 11 * Q r = 10 ^ (2 * r + 1) + 1 := by
  induction r with
  | zero => decide
  | succ r ih =>
    have hsum : Q (r + 1) = Q r + 90 * 100 ^ r := by
      unfold Q
      rw [Finset.sum_range_succ]
      ring
    have h100 : 100 ^ r = 10 ^ (2 * r) := by
      rw [show (100 : ℕ) = 10 ^ 2 by decide, ← pow_mul]
    have hpow : 10 ^ (2 * (r + 1) + 1) = 100 * 10 ^ (2 * r + 1) := by
      rw [show 2 * (r + 1) + 1 = (2 * r + 1) + 2 by omega, pow_add]; ring
    have hpow1 : 10 ^ (2 * r + 1) = 10 * 10 ^ (2 * r) := by
      rw [pow_add]; ring
    rw [hsum, h100, hpow]
    omega

private theorem ninety_nine_mul_cand (r : ℕ) :
    99 * ((1010 * ∑ i ∈ Finset.range r, (10 ^ 4) ^ i) * 10 + 1) + 1 = 10 ^ (4 * r + 2) := by
  induction r with
  | zero => decide
  | succ r ih =>
    rw [Finset.sum_range_succ]
    have hpow4 : (10 ^ 4) ^ r = 10 ^ (4 * r) := by rw [← pow_mul]
    have hpow_next : 10 ^ (4 * (r + 1) + 2) = 10000 * 10 ^ (4 * r + 2) := by
      rw [show 4 * (r + 1) + 2 = (4 * r + 2) + 4 by omega, pow_add]; ring
    have hpow_mid : 10 ^ (4 * r + 2) = 100 * 10 ^ (4 * r) := by
      rw [pow_add]; ring
    rw [hpow4, hpow_next]
    calc
      99 * ((1010 * (∑ i ∈ Finset.range r, (10 ^ 4) ^ i + 10 ^ (4 * r))) * 10 + 1) + 1
          = (99 * ((1010 * ∑ i ∈ Finset.range r, (10 ^ 4) ^ i) * 10 + 1) + 1) +
            999900 * 10 ^ (4 * r) := by ring
      _ = 10 ^ (4 * r + 2) + 999900 * 10 ^ (4 * r) := by rw [ih]
      _ = 10000 * 10 ^ (4 * r + 2) := by rw [hpow_mid]; ring

private theorem cand_eq_P_mul_Q (r : ℕ) :
    (1010 * ∑ i ∈ Finset.range r, (10 ^ 4) ^ i) * 10 + 1 = P r * Q r := by
  have h1 := nine_mul_P r
  have h2 := eleven_mul_Q r
  have h3 := ninety_nine_mul_cand r
  have hsq : 10 ^ (4 * r + 2) = 10 ^ (2 * r + 1) * 10 ^ (2 * r + 1) := by
    rw [← pow_add, show (2 * r + 1) + (2 * r + 1) = 4 * r + 2 by omega]
  have hPQ : 99 * (P r * Q r) + 1 = 10 ^ (4 * r + 2) := by
    have hprod : (9 * P r + 1) * (11 * Q r) = 10 ^ (2 * r + 1) * (10 ^ (2 * r + 1) + 1) := by
      rw [h1, h2]
    rw [hsq]
    have hexp : 99 * (P r * Q r) + 11 * Q r = 10 ^ (2 * r + 1) * 10 ^ (2 * r + 1) + 10 ^ (2 * r + 1) := by
      linarith [hprod]
    omega
  omega

private theorem one_lt_P (r : ℕ) (hr : 0 < r) : 1 < P r := by
  have h1 := nine_mul_P r
  have hpow : 10 ^ 3 ≤ 10 ^ (2 * r + 1) := Nat.pow_le_pow_right (by decide) (by omega)
  omega

private theorem one_lt_Q (r : ℕ) (hr : 0 < r) : 1 < Q r := by
  have h2 := eleven_mul_Q r
  have hpow : 10 ^ 3 ≤ 10 ^ (2 * r + 1) := Nat.pow_le_pow_right (by decide) (by omega)
  omega

private theorem digits_1010_len : (Nat.digits 10 1010).length = 4 := by decide

private theorem a_1010_eq_zero : a 1010 = 0 := by
  unfold a
  rw [if_neg (by decide : (1010 : ℕ) ≠ 0)]
  dsimp only
  rw [digits_1010_len]
  have hempty :
      {r : ℕ | 0 < r ∧ ((1010 * ∑ i ∈ Finset.range r, (10 ^ 4) ^ i) * 10 + 1).Prime} = ∅ := by
    ext r
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
    intro hr hp
    rw [cand_eq_P_mul_Q r] at hp
    have hP := one_lt_P r hr
    have hQ := one_lt_Q r hr
    rcases hp.eq_one_or_self_of_dvd (P r) ⟨Q r, rfl⟩ with h1 | hself
    · omega
    · have : P r * 1 < P r * Q r := Nat.mul_lt_mul_of_pos_left hQ (by omega)
      omega
  rw [hempty]
  exact Nat.sInf_empty

private theorem not_pow_ten_1010 : ∀ m : ℕ, 1010 ≠ 10 ^ m := by
  intro m
  by_cases hm : m ≤ 3
  · interval_cases m <;> decide
  · have hge : 10 ^ 4 ≤ 10 ^ m := Nat.pow_le_pow_right (by decide) (by omega)
    omega

/-- Exact refutation of `OeisA86766.conjecture2`. -/
theorem conjecture2_disproof_1010 :
    ¬ (∀ (n : ℕ), 0 < n → (∀ m : ℕ, n ≠ 10 ^ m) → a n ≠ 0) := by
  intro h
  exact h 1010 (by decide) not_pow_ten_1010 a_1010_eq_zero

end OeisA86766

#print axioms OeisA86766.conjecture2_disproof_1010
