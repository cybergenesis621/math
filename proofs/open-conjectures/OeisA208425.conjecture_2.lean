module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Algebra.CharP.Lemmas
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Data.Nat.Choose.Dvd
public import Mathlib.Data.Nat.Choose.Lucas
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Kernel-Verified Proof of `OeisA208425.conjecture_2` (Zhi-Wei Sun, 2016)

Upstream target (`FormalConjectures/OEIS/208425.lean`):
  `theorem OeisA208425.conjecture_2 (p : ℕ) (hp : p.Prime) (hmod : p % 3 = 1) :`
  `  (∑ k ∈ Finset.range p, a k) % (p ^ 2) = ((2 * (p - 1) / 3).choose ((p - 1) / 3)) % (p ^ 2)`

where `a n = ∑ k ∈ Finset.range (n + 1), n.choose k * (n - k).choose k * (n + k).choose k`.

## Proof Overview (100% elementary, zero placeholders, zero elliptic curves)
1. **Exact Hockey-Stick Reduction (`ℕ`):**
   `n.choose k * (n - k).choose k * (n + k).choose k = (3k).choose k * (2k).choose k * (n + k).choose (3k)`,
   and induction on `N` via `Nat.choose_succ_succ` yields:
   `∑ n ∈ Finset.range N, a n = ∑ k ∈ Finset.range N, (3k).choose k * (2k).choose k * (N + k).choose (3k + 1)`.
2. **Main Term (`k = m = (p - 1) / 3`, where `3m + 1 = p` and `m` is even):**
   `T(p, m) = (2m).choose m * ((p - 1).choose m * (p + m).choose m)`.
   In `ZMod (p ^ 2)`, `(m!)^2 * (p - 1).choose m * (p + m).choose m = ∏_{j=1}^m (p^2 - j^2) ≡ (-1)^m (m!)^2 = (m!)^2`.
   Cancelling `Nat.Coprime (m! ^ 2) (p ^ 2)` gives `T(p, m) ≡ (2m).choose m [MOD p^2]`.
3. **Remaining Terms (`k ≠ m`, `k ≤ N = (p - 1) / 2`):**
   Each `T(p, k)` is divisible by `p`, and `(T(p, k) / p : ZMod p) = ((2k).choose k : ZMod p) * (3k + 1)⁻¹`
   `= (-4)^k * (N.choose k) * (3k + 1)⁻¹`.
4. **Laurent-Frobenius Polynomial Antiderivative Functional in `Polynomial (ZMod p)`:**
   Using the exact `ring` identity
   `(4 * (1 - X^3)^3 - 27 * X^6)^N * (-2 - X^3) = -2 * (1 - 4 * X^3)^N - X^(3p) * (1 - 4 * X^3)^N`
   and applying the formal antiderivative functional `Φ(P) = ∑_{d} [p ∤ (d + 1)] P.coeff d / (d + 1)`:
   - `Φ(RHS) = -3 * J(N)` where `J(N) = ∑_{k ≤ N, k ≠ m} C(N, k) (-4)^k / (3k + 1)`.
   - Every `j ≠ m` term of `LHS` is a scalar multiple of `derivative (X^(3p - 6j - 2) * (1 - X^3)^(3j + 1))`,
     whose `Φ` vanishes identically by FTC (`eval 1 = 0`) plus Lucas-theorem cancellation of the two
     surviving `p ∣ k` terms (`k = p` and `k = 4p`, opposite signs since `p` is odd).
   - The `j = m` term of `LHS` is a scalar multiple of `X^(p-1) * (1 - X^3)^(p-1) * (-2 - X^3)`,
     whose `Φ` reduces to `-3 * ∑_{x : ZMod p} x⁻¹ = 0`.
   - Hence `-3 * J(N) = 0` in `ZMod p`, so `J(N) = 0`, completing `p^2 ∣ ∑_{k ≠ m} T(p, k)`.
-/

@[expose] public section

namespace OeisA208425

/-- Expansion of $\sum_{n \ge 0} \frac{(3n)!}{n!^3} \frac{x^{2n}}{(1-x)^{3n+1}}$, given by
$a(n) = \sum_{k=0}^n \binom{n}{k} \binom{n-k}{k} \binom{n+k}{k}$. -/
def a (n : ℕ) : ℕ :=
  ∑ k ∈ Finset.range (n + 1), n.choose k * (n - k).choose k * (n + k).choose k

end OeisA208425

namespace OeisA208425C2

open OeisA208425 Polynomial

/-! ### Part 1: Exact Hockey-Stick Identity over `ℕ` -/

private def termT (N k : ℕ) : ℕ :=
  (3 * k).choose k * (2 * k).choose k * (N + k).choose (3 * k + 1)

private lemma choose_triple_eq (n k : ℕ) :
    n.choose k * (n - k).choose k * (n + k).choose k =
      (3 * k).choose k * (2 * k).choose k * (n + k).choose (3 * k) := by
  by_cases h2k : 2 * k ≤ n
  · have hkn : k ≤ n := by omega
    have hk_nk : k ≤ n - k := by omega
    have hk_npk : k ≤ n + k := by omega
    have h3k_npk : 3 * k ≤ n + k := by omega
    have h1 := Nat.choose_mul_factorial_mul_factorial hkn
    have h2 := Nat.choose_mul_factorial_mul_factorial hk_nk
    have h3 := Nat.choose_mul_factorial_mul_factorial hk_npk
    have h4 := Nat.choose_mul_factorial_mul_factorial (show k ≤ 3 * k by omega)
    have h5 := Nat.choose_mul_factorial_mul_factorial (show k ≤ 2 * k by omega)
    have h6 := Nat.choose_mul_factorial_mul_factorial h3k_npk
    have hsub1 : n - k - k = n - 2 * k := by omega
    have hsub2 : n + k - k = n := by omega
    have hsub3 : 3 * k - k = 2 * k := by omega
    have hsub4 : 2 * k - k = k := by omega
    have hsub5 : n + k - 3 * k = n - 2 * k := by omega
    rw [hsub1] at h2
    rw [hsub2] at h3
    rw [hsub3] at h4
    rw [hsub4] at h5
    rw [hsub5] at h6
    set M := k.factorial ^ 3 * (n - 2 * k).factorial * (n - k).factorial *
      n.factorial * (3 * k).factorial * (2 * k).factorial
    have hM_pos : 0 < M := by
      dsimp only [M]
      positivity
    have hmul : (n.choose k * (n - k).choose k * (n + k).choose k) * M =
        ((3 * k).choose k * (2 * k).choose k * (n + k).choose (3 * k)) * M := by
      have hL : (n.choose k * (n - k).choose k * (n + k).choose k) *
          (k.factorial ^ 3 * (n - 2 * k).factorial * (n - k).factorial * n.factorial) =
          (n + k).factorial * n.factorial * (n - k).factorial := by
        calc
          (n.choose k * (n - k).choose k * (n + k).choose k) *
              (k.factorial ^ 3 * (n - 2 * k).factorial * (n - k).factorial * n.factorial)
              = (n.choose k * k.factorial * (n - k).factorial) *
                ((n - k).choose k * k.factorial * (n - 2 * k).factorial) *
                ((n + k).choose k * k.factorial * n.factorial) := by ring
          _ = n.factorial * (n - k).factorial * (n + k).factorial := by rw [h1, h2, h3]
          _ = (n + k).factorial * n.factorial * (n - k).factorial := by ring
      have hR : ((3 * k).choose k * (2 * k).choose k * (n + k).choose (3 * k)) *
          (k.factorial ^ 3 * (n - 2 * k).factorial * (3 * k).factorial * (2 * k).factorial) =
          (n + k).factorial * (3 * k).factorial * (2 * k).factorial := by
        calc
          ((3 * k).choose k * (2 * k).choose k * (n + k).choose (3 * k)) *
              (k.factorial ^ 3 * (n - 2 * k).factorial * (3 * k).factorial * (2 * k).factorial)
              = ((3 * k).choose k * k.factorial * (2 * k).factorial) *
                ((2 * k).choose k * k.factorial * k.factorial) *
                ((n + k).choose (3 * k) * (3 * k).factorial * (n - 2 * k).factorial) := by ring
          _ = (3 * k).factorial * (2 * k).factorial * (n + k).factorial := by rw [h4, h5, h6]
          _ = (n + k).factorial * (3 * k).factorial * (2 * k).factorial := by ring
      calc
        (n.choose k * (n - k).choose k * (n + k).choose k) * M
            = ((n.choose k * (n - k).choose k * (n + k).choose k) *
                (k.factorial ^ 3 * (n - 2 * k).factorial * (n - k).factorial * n.factorial)) *
                ((3 * k).factorial * (2 * k).factorial) := by dsimp only [M]; ring
        _ = ((n + k).factorial * n.factorial * (n - k).factorial) *
              ((3 * k).factorial * (2 * k).factorial) := by rw [hL]
        _ = ((n + k).factorial * (3 * k).factorial * (2 * k).factorial) *
              (n.factorial * (n - k).factorial) := by ring
        _ = (((3 * k).choose k * (2 * k).choose k * (n + k).choose (3 * k)) *
              (k.factorial ^ 3 * (n - 2 * k).factorial * (3 * k).factorial * (2 * k).factorial)) *
              (n.factorial * (n - k).factorial) := by rw [← hR]
        _ = ((3 * k).choose k * (2 * k).choose k * (n + k).choose (3 * k)) * M := by
              dsimp only [M]; ring
    exact Nat.eq_of_mul_eq_mul_right hM_pos hmul
  · have hlt1 : n - k < k := by omega
    have hlt2 : n + k < 3 * k := by omega
    rw [Nat.choose_eq_zero_of_lt hlt1, Nat.choose_eq_zero_of_lt hlt2]
    ring

private lemma sum_a_eq_hockey (N : ℕ) :
    ∑ n ∈ Finset.range N, a n = ∑ k ∈ Finset.range N, termT N k := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, ih]
    have haN : a N = ∑ k ∈ Finset.range (N + 1),
        (3 * k).choose k * (2 * k).choose k * (N + k).choose (3 * k) := by
      unfold a
      refine Finset.sum_congr rfl fun k _ => choose_triple_eq N k
    have htop0 : termT N N = 0 := by
      unfold termT
      rw [Nat.choose_eq_zero_of_lt (by omega : N + N < 3 * N + 1)]
      ring
    have hext : ∑ k ∈ Finset.range N, termT N k = ∑ k ∈ Finset.range (N + 1), termT N k := by
      rw [Finset.sum_range_succ, htop0, add_zero]
    rw [hext, haN, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    unfold termT
    have hpas : (N + 1 + k).choose (3 * k + 1) = (N + k).choose (3 * k) + (N + k).choose (3 * k + 1) := by
      rw [show N + 1 + k = (N + k) + 1 by omega, Nat.choose_succ_succ]
    rw [hpas]
    ring

private lemma termT_eq_zero_of_gt_half (p k : ℕ) (hk : (p - 1) / 2 < k) : termT p k = 0 := by
  unfold termT
  rw [Nat.choose_eq_zero_of_lt (by omega : p + k < 3 * k + 1)]
  ring

private lemma sum_a_eq_sum_half {p : ℕ} (hp : 1 ≤ p) :
    ∑ n ∈ Finset.range p, a n = ∑ k ∈ Finset.range ((p - 1) / 2 + 1), termT p k := by
  rw [sum_a_eq_hockey p]
  have hsub : Finset.range ((p - 1) / 2 + 1) ⊆ Finset.range p := by
    intro k hk
    rw [Finset.mem_range] at hk ⊢
    omega
  symm
  refine Finset.sum_subset hsub fun k _ hnot => ?_
  rw [Finset.mem_range] at hnot
  exact termT_eq_zero_of_gt_half p k (by omega)

/-! ### Part 2: Main Term `k = m = (p - 1) / 3` modulo `p ^ 2` -/

private lemma prod_Icc_eq_factorial (m : ℕ) : ∏ j ∈ Finset.Icc 1 m, j = m.factorial := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hsplit : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hsplit, Finset.prod_insert (by simp), ih, Nat.factorial_succ]

private lemma choose_pred_mul_factorial {p m : ℕ} (hm : m < p) :
    (p - 1).choose m * m.factorial = ∏ j ∈ Finset.Icc 1 m, (p - j) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hm' : m < p := by omega
    have hsplit : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hsplit, Finset.prod_insert (by simp), ← ih hm']
    have hch : (p - 1).choose (m + 1) * (m + 1) = (p - 1).choose m * (p - (m + 1)) := by
      have h1 := Nat.choose_succ_right_eq (p - 1) m
      have hsub : p - 1 - m = p - (m + 1) := by omega
      rw [hsub] at h1
      linarith
    calc
      (p - 1).choose (m + 1) * (m + 1).factorial
          = ((p - 1).choose (m + 1) * (m + 1)) * m.factorial := by rw [Nat.factorial_succ]; ring
      _ = ((p - 1).choose m * (p - (m + 1))) * m.factorial := by rw [hch]
      _ = (p - (m + 1)) * ((p - 1).choose m * m.factorial) := by ring

private lemma choose_add_mul_factorial (p m : ℕ) :
    (p + m).choose m * m.factorial = ∏ j ∈ Finset.Icc 1 m, (p + j) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hsplit : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hsplit, Finset.prod_insert (by simp), ← ih]
    have hch : (p + (m + 1)).choose (m + 1) * (m + 1) = (p + m).choose m * (p + (m + 1)) := by
      have h1 := Nat.add_one_mul_choose_eq (p + m) m
      have hadd : p + m + 1 = p + (m + 1) := by omega
      rw [hadd] at h1
      linarith
    calc
      (p + (m + 1)).choose (m + 1) * (m + 1).factorial
          = ((p + (m + 1)).choose (m + 1) * (m + 1)) * m.factorial := by rw [Nat.factorial_succ]; ring
      _ = ((p + m).choose m * (p + (m + 1))) * m.factorial := by rw [hch]
      _ = (p + (m + 1)) * ((p + m).choose m * m.factorial) := by ring

private lemma main_term_modEq_sq {p : ℕ} (hp : p.Prime) (hmod : p % 3 = 1) :
    termT p ((p - 1) / 3) ≡ (2 * ((p - 1) / 3)).choose ((p - 1) / 3) [MOD p ^ 2] := by
  have hp2 : p ≠ 2 := by intro h; subst h; omega
  have hp_odd : Odd p := hp.odd_of_ne_two hp2
  set m := (p - 1) / 3
  have h3m : 3 * m + 1 = p := by omega
  have hm_lt : m < p := by omega
  have hm_even : Even m := by
    rcases hp_odd with ⟨r, hr⟩
    exact ⟨(p - 1) / 6, by omega⟩
  have hT_eq : termT p m = (2 * m).choose m * ((p - 1).choose m * (p + m).choose m) := by
    unfold termT
    have h3meq : 3 * m = p - 1 := by omega
    rw [h3m, h3meq]
    have hsym : (p + m).choose p = (p + m).choose m := by
      rw [Nat.choose_symm_add]
    rw [hsym]
    ring
  rw [hT_eq]
  suffices h1 : (p - 1).choose m * (p + m).choose m ≡ 1 [MOD p ^ 2] by
    simpa [mul_one] using h1.mul_left ((2 * m).choose m)
  have hcop_m : Nat.Coprime m.factorial p :=
    (hp.coprime_iff_not_dvd.mpr (mt hp.dvd_factorial.mp (by omega))).symm
  have hcop : Nat.Coprime (m.factorial ^ 2) (p ^ 2) := (hcop_m.pow_left 2).pow_right 2
  apply Nat.ModEq.cancel_left_of_coprime hcop.symm
  rw [mul_one, Nat.ModEq, ← ZMod.natCast_eq_natCast_iff']
  have hnat_prod : m.factorial ^ 2 * ((p - 1).choose m * (p + m).choose m) =
      ∏ j ∈ Finset.Icc 1 m, ((p - j) * (p + j)) := by
    rw [Finset.prod_mul_distrib, ← choose_pred_mul_factorial hm_lt, ← choose_add_mul_factorial p m]
    ring
  rw [hnat_prod]
  push_cast
  have hterm : ∀ j ∈ Finset.Icc 1 m,
      (((p - j : ℕ) : ZMod (p ^ 2)) * ((p : ZMod (p ^ 2)) + (j : ZMod (p ^ 2)))) =
        -((j : ZMod (p ^ 2)) ^ 2) := fun j hj => by
    have hjp : j ≤ p := by have := (Finset.mem_Icc.mp hj).2; omega
    rw [Nat.cast_sub hjp]
    have hp2_zero : ((p : ZMod (p ^ 2)) ^ 2) = 0 := by
      rw [← Nat.cast_pow]
      exact ZMod.natCast_self (p ^ 2)
    calc
      ((p : ZMod (p ^ 2)) - (j : ZMod (p ^ 2))) * ((p : ZMod (p ^ 2)) + (j : ZMod (p ^ 2)))
          = (p : ZMod (p ^ 2)) ^ 2 - (j : ZMod (p ^ 2)) ^ 2 := by ring
      _ = 0 - (j : ZMod (p ^ 2)) ^ 2 := by rw [hp2_zero]
      _ = -((j : ZMod (p ^ 2)) ^ 2) := by ring
  rw [Finset.prod_congr rfl hterm]
  have hneg_prod : ∏ j ∈ Finset.Icc 1 m, -((j : ZMod (p ^ 2)) ^ 2) =
      (-1 : ZMod (p ^ 2)) ^ m * (∏ j ∈ Finset.Icc 1 m, (j : ZMod (p ^ 2))) ^ 2 := by
    have hcard : (Finset.Icc 1 m).card = m := by simp
    calc
      ∏ j ∈ Finset.Icc 1 m, -((j : ZMod (p ^ 2)) ^ 2)
          = ∏ j ∈ Finset.Icc 1 m, ((-1 : ZMod (p ^ 2)) * (j : ZMod (p ^ 2)) ^ 2) := by
            refine Finset.prod_congr rfl fun j _ => by ring
      _ = (∏ _j ∈ Finset.Icc 1 m, (-1 : ZMod (p ^ 2))) *
            (∏ j ∈ Finset.Icc 1 m, (j : ZMod (p ^ 2)) ^ 2) := Finset.prod_mul_distrib
      _ = (-1 : ZMod (p ^ 2)) ^ m * (∏ j ∈ Finset.Icc 1 m, (j : ZMod (p ^ 2))) ^ 2 := by
            rw [Finset.prod_const, hcard, Finset.prod_pow]
  rw [hneg_prod, hm_even.neg_one_pow, one_mul]
  have hfac_cast : (∏ j ∈ Finset.Icc 1 m, (j : ZMod (p ^ 2))) = (m.factorial : ZMod (p ^ 2)) := by
    have := congrArg (fun x : ℕ => (x : ZMod (p ^ 2))) (prod_Icc_eq_factorial m)
    simpa using this
  rw [hfac_cast]

/-! ### Part 3: `p`-Divisibility and `ZMod p` Quotient of Off-Diagonal Terms `k ≠ m` -/

private lemma termT_mul_fact_eq {p k : ℕ} (hp : 1 ≤ p) (hk : 2 * k < p) :
    (3 * k + 1) * termT p k * k.factorial ^ 3 * (p - 1 - 2 * k).factorial =
      p * (p - 1).factorial * (∏ j ∈ Finset.Icc 1 k, (p + j)) := by
  have h3k1 : 3 * k + 1 ≤ p + k := by omega
  have h1 := Nat.choose_mul_factorial_mul_factorial (show k ≤ 3 * k by omega)
  have h2 := Nat.choose_mul_factorial_mul_factorial (show k ≤ 2 * k by omega)
  have h3 := Nat.choose_mul_factorial_mul_factorial h3k1
  rw [show 3 * k - k = 2 * k by omega] at h1
  rw [show 2 * k - k = k by omega] at h2
  rw [show p + k - (3 * k + 1) = p - 1 - 2 * k by omega] at h3
  have hpk_fac : (p + k).factorial = p * (p - 1).factorial * (∏ j ∈ Finset.Icc 1 k, (p + j)) := by
    have hbase : p.factorial = p * (p - 1).factorial := by
      cases p with
      | zero => omega
      | succ p' => simp [Nat.factorial_succ]
    rw [← hbase]
    clear h1 h2 h3 h3k1 hk
    induction k with
    | zero => simp
    | succ k ih =>
      have hsplit : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hsplit, Finset.prod_insert (by simp)]
      have hadd : p + (k + 1) = (p + k) + 1 := by omega
      rw [hadd, Nat.factorial_succ, ih]
      ring
  have hmul : ((3 * k + 1) * termT p k * k.factorial ^ 3 * (p - 1 - 2 * k).factorial) *
      ((3 * k).factorial * (2 * k).factorial) =
      (p * (p - 1).factorial * (∏ j ∈ Finset.Icc 1 k, (p + j))) *
      ((3 * k).factorial * (2 * k).factorial) := by
    rw [← hpk_fac]
    unfold termT
    calc
      ((3 * k + 1) * ((3 * k).choose k * (2 * k).choose k * (p + k).choose (3 * k + 1)) *
          k.factorial ^ 3 * (p - 1 - 2 * k).factorial) * ((3 * k).factorial * (2 * k).factorial)
          = ((3 * k).choose k * k.factorial * (2 * k).factorial) *
            ((2 * k).choose k * k.factorial * k.factorial) *
            ((p + k).choose (3 * k + 1) * (3 * k + 1).factorial * (p - 1 - 2 * k).factorial) := by
            rw [Nat.factorial_succ (3 * k)]; ring
      _ = (3 * k).factorial * (2 * k).factorial * (p + k).factorial := by rw [h1, h2, h3]
      _ = (p + k).factorial * ((3 * k).factorial * (2 * k).factorial) := by ring
  exact Nat.eq_of_mul_eq_mul_right (by positivity) hmul

private lemma factorial_pred_zmod {p r : ℕ} [Fact p.Prime] (hr : r < p) :
    ((p - 1).factorial : ZMod p) =
      (-1 : ZMod p) ^ r * ((r.factorial : ℕ) : ZMod p) * (((p - 1 - r).factorial : ℕ) : ZMod p) := by
  induction r with
  | zero => simp
  | succ r ih =>
    have hr' : r < p := by omega
    have hstep : (p - 1 - r).factorial = (p - 1 - r) * (p - 1 - (r + 1)).factorial := by
      have : p - 1 - r = (p - 1 - (r + 1)) + 1 := by omega
      rw [this, Nat.factorial_succ]
    rw [ih hr', hstep]
    push_cast
    have hcast_sub : ((p - 1 - r : ℕ) : ZMod p) = -((r + 1 : ℕ) : ZMod p) := by
      have hle : r + 1 ≤ p := by omega
      have heq : p - 1 - r = p - (r + 1) := by omega
      rw [heq, Nat.cast_sub hle, ZMod.natCast_self, zero_sub]
    rw [hcast_sub, Nat.factorial_succ]
    push_cast
    rw [pow_succ]
    ring

private lemma termT_dvd_and_quot_zmod {p k : ℕ} [Fact p.Prime]
    (hk : 2 * k < p) (hne : 3 * k + 1 ≠ p) :
    p ∣ termT p k ∧
      ((termT p k / p : ℕ) : ZMod p) =
        ((2 * k).choose k : ZMod p) * ((3 * k + 1 : ℕ) : ZMod p)⁻¹ := by
  have hp : p.Prime := Fact.out
  have hpos : 1 ≤ p := hp.one_le
  have heq := termT_mul_fact_eq hpos hk
  have h3k1_ndvd : ¬ p ∣ (3 * k + 1) := by
    intro hd
    have hlt2p : 3 * k + 1 < 2 * p := by omega
    obtain ⟨c, hc⟩ := hd
    have hc_lt : c < 2 := by nlinarith
    have : c = 0 ∨ c = 1 := by omega
    rcases this with rfl | rfl <;> omega
  have hk_fac_ndvd : ¬ p ∣ k.factorial := mt hp.dvd_factorial.mp (by omega)
  have hsub_fac_ndvd : ¬ p ∣ (p - 1 - 2 * k).factorial := mt hp.dvd_factorial.mp (by omega)
  have hdvd_lhs : p ∣ (3 * k + 1) * termT p k * k.factorial ^ 3 * (p - 1 - 2 * k).factorial := by
    rw [heq]
    exact ⟨(p - 1).factorial * (∏ j ∈ Finset.Icc 1 k, (p + j)), by ring⟩
  have hp_dvd_T : p ∣ termT p k := by
    have h1 := (hp.dvd_mul.mp hdvd_lhs).resolve_right hsub_fac_ndvd
    have h2 := (hp.dvd_mul.mp h1).resolve_right (fun h => hk_fac_ndvd (hp.dvd_of_dvd_pow h))
    exact (hp.dvd_mul.mp h2).resolve_left h3k1_ndvd
  refine ⟨hp_dvd_T, ?_⟩
  set q := termT p k / p
  have hTq : termT p k = p * q := (Nat.mul_div_cancel' hp_dvd_T).symm
  have hcancel : (3 * k + 1) * q * k.factorial ^ 3 * (p - 1 - 2 * k).factorial =
      (p - 1).factorial * (∏ j ∈ Finset.Icc 1 k, (p + j)) := by
    have hmul : p * ((3 * k + 1) * q * k.factorial ^ 3 * (p - 1 - 2 * k).factorial) =
        p * ((p - 1).factorial * (∏ j ∈ Finset.Icc 1 k, (p + j))) := by
      calc
        p * ((3 * k + 1) * q * k.factorial ^ 3 * (p - 1 - 2 * k).factorial)
            = (3 * k + 1) * (p * q) * k.factorial ^ 3 * (p - 1 - 2 * k).factorial := by ring
        _ = (3 * k + 1) * termT p k * k.factorial ^ 3 * (p - 1 - 2 * k).factorial := by rw [← hTq]
        _ = p * (p - 1).factorial * (∏ j ∈ Finset.Icc 1 k, (p + j)) := heq
        _ = p * ((p - 1).factorial * (∏ j ∈ Finset.Icc 1 k, (p + j))) := by ring
    exact Nat.eq_of_mul_eq_mul_left hp.pos hmul
  have hcast := congrArg (fun x : ℕ => (x : ZMod p)) hcancel
  push_cast at hcast
  have hprod_k : (∏ j ∈ Finset.Icc 1 k, ((p : ZMod p) + (j : ZMod p))) = (k.factorial : ZMod p) := by
    have h1 : ∀ j ∈ Finset.Icc 1 k, ((p : ZMod p) + (j : ZMod p)) = (j : ZMod p) := by
      intro j _; rw [ZMod.natCast_self, zero_add]
    rw [Finset.prod_congr rfl h1]
    have := congrArg (fun x : ℕ => (x : ZMod p)) (prod_Icc_eq_factorial k)
    simpa using this
  have hfac2k := factorial_pred_zmod (p := p) (r := 2 * k) hk
  have hneg_even : (-1 : ZMod p) ^ (2 * k) = 1 := by
    rw [pow_mul]; norm_num
  rw [hneg_even, one_mul] at hfac2k
  rw [hprod_k, hfac2k] at hcast
  have h2k_choose : ((2 * k).factorial : ZMod p) =
      ((2 * k).choose k : ZMod p) * (k.factorial : ZMod p) ^ 2 := by
    have hnat := Nat.choose_mul_factorial_mul_factorial (show k ≤ 2 * k by omega)
    rw [show 2 * k - k = k by omega] at hnat
    have := congrArg (fun x : ℕ => (x : ZMod p)) hnat
    push_cast at this
    rw [← this]; ring
  rw [h2k_choose] at hcast
  have hk_ne0 : (k.factorial : ZMod p) ≠ 0 := by
    intro h0; exact hk_fac_ndvd ((ZMod.natCast_eq_zero_iff _ p).mp h0)
  have hsub_ne0 : ((p - 1 - 2 * k).factorial : ZMod p) ≠ 0 := by
    intro h0; exact hsub_fac_ndvd ((ZMod.natCast_eq_zero_iff _ p).mp h0)
  have h3k1_ne0 : ((3 * k + 1 : ℕ) : ZMod p) ≠ 0 := by
    intro h0; exact h3k1_ndvd ((ZMod.natCast_eq_zero_iff _ p).mp h0)
  have hmul_ne0 : (k.factorial : ZMod p) ^ 3 * ((p - 1 - 2 * k).factorial : ZMod p) ≠ 0 :=
    mul_ne_zero (pow_ne_zero 3 hk_ne0) hsub_ne0
  have hstep1 : (((3 * k + 1 : ℕ) : ZMod p) * (q : ZMod p)) *
      ((k.factorial : ZMod p) ^ 3 * ((p - 1 - 2 * k).factorial : ZMod p)) =
      ((2 * k).choose k : ZMod p) *
      ((k.factorial : ZMod p) ^ 3 * ((p - 1 - 2 * k).factorial : ZMod p)) := by
    calc
      (((3 * k + 1 : ℕ) : ZMod p) * (q : ZMod p)) *
          ((k.factorial : ZMod p) ^ 3 * ((p - 1 - 2 * k).factorial : ZMod p))
          = ((3 * k + 1 : ℕ) : ZMod p) * (q : ZMod p) * (k.factorial : ZMod p) ^ 3 *
              ((p - 1 - 2 * k).factorial : ZMod p) := by ring
      _ = ((2 * k).choose k : ZMod p) * (k.factorial : ZMod p) ^ 2 *
            ((p - 1 - 2 * k).factorial : ZMod p) * (k.factorial : ZMod p) := by
              simpa [Nat.cast_add, Nat.cast_mul] using hcast
      _ = ((2 * k).choose k : ZMod p) *
            ((k.factorial : ZMod p) ^ 3 * ((p - 1 - 2 * k).factorial : ZMod p)) := by ring
  have hstep2 : ((3 * k + 1 : ℕ) : ZMod p) * (q : ZMod p) = ((2 * k).choose k : ZMod p) :=
    mul_right_cancel₀ hmul_ne0 hstep1
  calc
    (q : ZMod p) = ((3 * k + 1 : ℕ) : ZMod p)⁻¹ * (((3 * k + 1 : ℕ) : ZMod p) * (q : ZMod p)) := by
      rw [← mul_assoc, inv_mul_cancel₀ h3k1_ne0, one_mul]
    _ = ((3 * k + 1 : ℕ) : ZMod p)⁻¹ * ((2 * k).choose k : ZMod p) := by rw [hstep2]
    _ = ((2 * k).choose k : ZMod p) * ((3 * k + 1 : ℕ) : ZMod p)⁻¹ := mul_comm _ _

private lemma centralBinom_eq_half_choose_zmod {p : ℕ} [Fact p.Prime] (hp_odd : Odd p) :
    ∀ k ≤ (p - 1) / 2,
      ((2 * k).choose k : ZMod p) = (-4 : ZMod p) ^ k * (((p - 1) / 2).choose k : ZMod p) := by
  have hp : p.Prime := Fact.out
  set N := (p - 1) / 2
  have h2N : 2 * N + 1 = p := by rcases hp_odd with ⟨r, rfl⟩; omega
  intro k
  induction k with
  | zero => intro _; simp
  | succ k ih =>
    intro hk1
    have hk : k ≤ N := by omega
    have hk1_ne0 : ((k + 1 : ℕ) : ZMod p) ≠ 0 := by
      intro h0
      have hd : p ∣ (k + 1) := (ZMod.natCast_eq_zero_iff _ p).mp h0
      have := Nat.le_of_dvd (by omega) hd
      omega
    have hnat_L : (k + 1) * (2 * (k + 1)).choose (k + 1) = (4 * k + 2) * (2 * k).choose k := by
      have h1 := Nat.choose_mul_factorial_mul_factorial (show k + 1 ≤ 2 * (k + 1) by omega)
      have h2 := Nat.choose_mul_factorial_mul_factorial (show k ≤ 2 * k by omega)
      rw [show 2 * (k + 1) - (k + 1) = k + 1 by omega] at h1
      rw [show 2 * k - k = k by omega] at h2
      have hmul : ((k + 1) * (2 * (k + 1)).choose (k + 1)) * (k.factorial ^ 2 * (k + 1)) =
          ((4 * k + 2) * (2 * k).choose k) * (k.factorial ^ 2 * (k + 1)) := by
        calc
          ((k + 1) * (2 * (k + 1)).choose (k + 1)) * (k.factorial ^ 2 * (k + 1))
              = (2 * (k + 1)).choose (k + 1) * (k + 1).factorial * (k + 1).factorial := by
                rw [Nat.factorial_succ]; ring
          _ = (2 * (k + 1)).factorial := h1
          _ = (2 * k + 2) * (2 * k + 1) * (2 * k).factorial := by
                rw [show 2 * (k + 1) = (2 * k + 1) + 1 by omega, Nat.factorial_succ, Nat.factorial_succ]; ring
          _ = (2 * k + 2) * (2 * k + 1) * ((2 * k).choose k * k.factorial * k.factorial) := by rw [← h2]
          _ = ((4 * k + 2) * (2 * k).choose k) * (k.factorial ^ 2 * (k + 1)) := by ring
      exact Nat.eq_of_mul_eq_mul_right (by positivity) hmul
    have hnat_R : (k + 1) * N.choose (k + 1) = (N - k) * N.choose k := by
      have := Nat.choose_succ_right_eq N k
      linarith
    have hcL := congrArg (fun x : ℕ => (x : ZMod p)) hnat_L
    have hcR := congrArg (fun x : ℕ => (x : ZMod p)) hnat_R
    push_cast at hcL hcR
    have h4N : (-4 : ZMod p) * ((N - k : ℕ) : ZMod p) = ((4 * k + 2 : ℕ) : ZMod p) := by
      rw [Nat.cast_sub hk]
      have h2N_z : (2 : ZMod p) * (N : ZMod p) = -1 := by
        have h0 : (2 : ZMod p) * (N : ZMod p) + 1 = 0 := by
          have := congrArg (fun x : ℕ => (x : ZMod p)) h2N
          push_cast at this
          simpa using this
        exact eq_neg_of_add_eq_zero_left h0
      push_cast
      calc (-4 : ZMod p) * ((N : ZMod p) - (k : ZMod p))
          = -2 * ((2 : ZMod p) * (N : ZMod p)) + 4 * (k : ZMod p) := by ring
        _ = -2 * (-1) + 4 * (k : ZMod p) := by rw [h2N_z]
        _ = 4 * (k : ZMod p) + 2 := by ring
    have hmul_eq : ((k + 1 : ℕ) : ZMod p) * ((2 * (k + 1)).choose (k + 1) : ZMod p) =
        ((k + 1 : ℕ) : ZMod p) * ((-4 : ZMod p) ^ (k + 1) * (N.choose (k + 1) : ZMod p)) := by
      calc
        ((k + 1 : ℕ) : ZMod p) * ((2 * (k + 1)).choose (k + 1) : ZMod p)
            = ((4 * k + 2 : ℕ) : ZMod p) * ((2 * k).choose k : ZMod p) := by
              simpa [Nat.cast_add, Nat.cast_mul] using hcL
        _ = ((-4 : ZMod p) * ((N - k : ℕ) : ZMod p)) * ((-4 : ZMod p) ^ k * (N.choose k : ZMod p)) := by
              rw [← h4N, ih hk]
        _ = (-4 : ZMod p) ^ (k + 1) * (((N - k : ℕ) : ZMod p) * (N.choose k : ZMod p)) := by
              rw [pow_succ]; ring
        _ = (-4 : ZMod p) ^ (k + 1) * (((k + 1 : ℕ) : ZMod p) * (N.choose (k + 1) : ZMod p)) := by
              rw [← hcR]; push_cast; ring
        _ = ((k + 1 : ℕ) : ZMod p) * ((-4 : ZMod p) ^ (k + 1) * (N.choose (k + 1) : ZMod p)) := by ring
    exact mul_left_cancel₀ hk1_ne0 hmul_eq

/-! ### Part 4: Formal Antiderivative Functional `Φ` on `Polynomial (ZMod p)` -/

private noncomputable def Phi {p : ℕ} [Fact p.Prime] (P : Polynomial (ZMod p)) : ZMod p :=
  ∑ d ∈ P.support, P.coeff d * ((d + 1 : ℕ) : ZMod p)⁻¹

private lemma Phi_eq_sum_range {p : ℕ} [Fact p.Prime] (P : Polynomial (ZMod p)) {B : ℕ}
    (hB : ∀ d ∈ P.support, d < B) :
    Phi P = ∑ d ∈ Finset.range B, P.coeff d * ((d + 1 : ℕ) : ZMod p)⁻¹ := by
  unfold Phi
  refine Finset.sum_subset (fun d hd => Finset.mem_range.mpr (hB d hd)) ?_
  intro d _ hnot
  have h0 : P.coeff d = 0 := Polynomial.notMem_support_iff.mp hnot
  rw [h0, zero_mul]

private lemma Phi_add {p : ℕ} [Fact p.Prime] (P Q : Polynomial (ZMod p)) :
    Phi (P + Q) = Phi P + Phi Q := by
  set B := max P.natDegree Q.natDegree + 1
  have hP : ∀ d ∈ P.support, d < B := fun d hd => by
    have := Polynomial.le_natDegree_of_mem_supp d hd; omega
  have hQ : ∀ d ∈ Q.support, d < B := fun d hd => by
    have := Polynomial.le_natDegree_of_mem_supp d hd; omega
  have hPQ : ∀ d ∈ (P + Q).support, d < B := fun d hd => by
    have h1 := Polynomial.le_natDegree_of_mem_supp d hd
    have h2 := Polynomial.natDegree_add_le P Q
    omega
  rw [Phi_eq_sum_range (P + Q) hPQ, Phi_eq_sum_range P hP, Phi_eq_sum_range Q hQ,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun d _ => by rw [Polynomial.coeff_add]; ring

private lemma Phi_neg {p : ℕ} [Fact p.Prime] (P : Polynomial (ZMod p)) :
    Phi (-P) = -Phi P := by
  set B := P.natDegree + 1
  have hP : ∀ d ∈ P.support, d < B := fun d hd => by
    have := Polynomial.le_natDegree_of_mem_supp d hd; omega
  have hneg : ∀ d ∈ (-P).support, d < B := fun d hd => by
    have h1 := Polynomial.le_natDegree_of_mem_supp d hd
    rw [Polynomial.natDegree_neg] at h1; omega
  rw [Phi_eq_sum_range (-P) hneg, Phi_eq_sum_range P hP, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun d _ => by rw [Polynomial.coeff_neg]; ring

private lemma Phi_sub {p : ℕ} [Fact p.Prime] (P Q : Polynomial (ZMod p)) :
    Phi (P - Q) = Phi P - Phi Q := by
  rw [sub_eq_add_neg, Phi_add, Phi_neg, sub_eq_add_neg]

private lemma Phi_C_mul {p : ℕ} [Fact p.Prime] (c : ZMod p) (P : Polynomial (ZMod p)) :
    Phi (C c * P) = c * Phi P := by
  set B := P.natDegree + 1
  have hP : ∀ d ∈ P.support, d < B := fun d hd => by
    have := Polynomial.le_natDegree_of_mem_supp d hd; omega
  have hcP : ∀ d ∈ (C c * P).support, d < B := fun d hd => by
    have h1 := Polynomial.le_natDegree_of_mem_supp d hd
    have h2 : (C c * P).natDegree ≤ P.natDegree := Polynomial.natDegree_C_mul_le c P
    omega
  rw [Phi_eq_sum_range (C c * P) hcP, Phi_eq_sum_range P hP, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d _ => by rw [Polynomial.coeff_C_mul]; ring

private lemma Phi_sum {p : ℕ} [Fact p.Prime] {ι : Type*} (s : Finset ι) (f : ι → Polynomial (ZMod p)) :
    Phi (∑ i ∈ s, f i) = ∑ i ∈ s, Phi (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Phi]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, Phi_add, ih]

private lemma Phi_X_pow {p : ℕ} [Fact p.Prime] (d : ℕ) :
    Phi ((X : Polynomial (ZMod p)) ^ d) = ((d + 1 : ℕ) : ZMod p)⁻¹ := by
  have hB : ∀ k ∈ ((X : Polynomial (ZMod p)) ^ d).support, k < d + 1 := fun k hk => by
    have := Polynomial.le_natDegree_of_mem_supp k hk
    have hdeg : ((X : Polynomial (ZMod p)) ^ d).natDegree ≤ d := Polynomial.natDegree_X_pow_le d
    omega
  rw [Phi_eq_sum_range _ hB]
  rw [Finset.sum_eq_single d]
  · simp [Polynomial.coeff_X_pow]
  · intro b _ hb; simp [Polynomial.coeff_X_pow, hb]
  · intro h; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self d)) h

private lemma Phi_X_pow_mul_p {p : ℕ} [Fact p.Prime] (r : ℕ) (P : Polynomial (ZMod p)) :
    Phi (X ^ (r * p) * P) = Phi P := by
  set B := P.natDegree + 1
  have hP : ∀ d ∈ P.support, d < B := fun d hd => by
    have := Polynomial.le_natDegree_of_mem_supp d hd; omega
  have hXP : ∀ d ∈ (X ^ (r * p) * P).support, d < r * p + B := fun d hd => by
    have h1 := Polynomial.le_natDegree_of_mem_supp d hd
    have h2 : (X ^ (r * p) * P).natDegree ≤ r * p + P.natDegree := by
      have := Polynomial.natDegree_mul_le (p := (X : Polynomial (ZMod p)) ^ (r * p)) (q := P)
      have hx := Polynomial.natDegree_X_pow_le (R := ZMod p) (r * p)
      omega
    omega
  rw [Phi_eq_sum_range (X ^ (r * p) * P) hXP, Phi_eq_sum_range P hP]
  have hsplit : Finset.range (r * p + B) = Finset.range (r * p) ∪ Finset.Ico (r * p) (r * p + B) := by
    ext x; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
  rw [hsplit, Finset.sum_union (by
    rw [Finset.disjoint_left]; intro x hx1 hx2; rw [Finset.mem_range] at hx1; rw [Finset.mem_Ico] at hx2; omega)]
  have hlow : ∑ d ∈ Finset.range (r * p), (X ^ (r * p) * P).coeff d * ((d + 1 : ℕ) : ZMod p)⁻¹ = 0 := by
    refine Finset.sum_eq_zero fun d hd => ?_
    rw [Finset.mem_range] at hd
    rw [Polynomial.coeff_X_pow_mul', if_neg (by omega), zero_mul]
  rw [hlow, zero_add]
  refine Finset.sum_bij (fun d _ => d - r * p) ?_ ?_ ?_ ?_
  · intro d hd; rw [Finset.mem_Ico] at hd; rw [Finset.mem_range]; omega
  · intro a ha b hb hab; rw [Finset.mem_Ico] at ha hb; omega
  · intro b hb; rw [Finset.mem_range] at hb
    exact ⟨r * p + b, Finset.mem_Ico.mpr (by omega), by omega⟩
  · intro d hd
    rw [Finset.mem_Ico] at hd
    rw [Polynomial.coeff_X_pow_mul', if_pos hd.1]
    have hcast : ((d + 1 : ℕ) : ZMod p) = ((d - r * p + 1 : ℕ) : ZMod p) := by
      have hdeq : d + 1 = r * p + (d - r * p + 1) := by omega
      rw [hdeq]; push_cast; simp
    rw [hcast]

private lemma Phi_derivative {p : ℕ} [Fact p.Prime] (G : Polynomial (ZMod p)) :
    Phi (Polynomial.derivative G) =
      G.eval 1 - ∑ k ∈ Finset.range (G.natDegree + 1), if p ∣ k then G.coeff k else 0 := by
  set B := G.natDegree + 1
  have hd_supp : ∀ d ∈ (Polynomial.derivative G).support, d < B := fun d hd => by
    have h1 := Polynomial.le_natDegree_of_mem_supp d hd
    have h2 := Polynomial.natDegree_derivative_le G
    omega
  rw [Phi_eq_sum_range (Polynomial.derivative G) hd_supp]
  have heval : G.eval 1 = ∑ k ∈ Finset.range (B + 1), G.coeff k := by
    rw [Polynomial.eval_eq_sum_range' (n := B + 1) (by omega)]
    simp
  have htop0 : G.coeff B = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
  have hshift : ∑ k ∈ Finset.range (B + 1), G.coeff k =
      G.coeff 0 + ∑ d ∈ Finset.range B, G.coeff (d + 1) := by
    rw [Finset.sum_range_succ']
    ring
  have hfilter_shift : (∑ k ∈ Finset.range (B + 1), if p ∣ k then G.coeff k else 0) =
      G.coeff 0 + ∑ d ∈ Finset.range B, if p ∣ (d + 1) then G.coeff (d + 1) else 0 := by
    rw [Finset.sum_range_succ']
    simp only [dvd_zero, ↓reduceIte]
    ring
  have hfilter_B : (∑ k ∈ Finset.range (B + 1), if p ∣ k then G.coeff k else 0) =
      ∑ k ∈ Finset.range B, if p ∣ k then G.coeff k else 0 := by
    rw [Finset.sum_range_succ, htop0]
    simp
  rw [heval, ← hfilter_B, hshift, hfilter_shift]
  have hdiff : (G.coeff 0 + ∑ d ∈ Finset.range B, G.coeff (d + 1)) -
      (G.coeff 0 + ∑ d ∈ Finset.range B, if p ∣ (d + 1) then G.coeff (d + 1) else 0) =
      ∑ d ∈ Finset.range B, (if p ∣ (d + 1) then 0 else G.coeff (d + 1)) := by
    have : (G.coeff 0 + ∑ d ∈ Finset.range B, G.coeff (d + 1)) -
        (G.coeff 0 + ∑ d ∈ Finset.range B, if p ∣ (d + 1) then G.coeff (d + 1) else 0) =
        ∑ d ∈ Finset.range B, (G.coeff (d + 1) - if p ∣ (d + 1) then G.coeff (d + 1) else 0) := by
      rw [Finset.sum_sub_distrib]; ring
    rw [this]
    refine Finset.sum_congr rfl fun d _ => by split_ifs <;> ring
  rw [hdiff]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [Polynomial.coeff_derivative]
  by_cases hdvd : p ∣ (d + 1)
  · have hz : ((d + 1 : ℕ) : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ p).mpr hdvd
    rw [if_pos hdvd, hz, inv_zero, mul_zero]
  · have hnz : ((d + 1 : ℕ) : ZMod p) ≠ 0 := mt (ZMod.natCast_eq_zero_iff _ p).mp hdvd
    rw [if_neg hdvd, mul_assoc]
    have hcast : ((d : ZMod p) + 1) = ((d + 1 : ℕ) : ZMod p) := by push_cast; rfl
    rw [hcast, mul_inv_cancel₀ hnz, mul_one]

/-! ### Part 5: Vanishing of `J(N)` for `p ≡ 1 (mod 3)` via Antiderivative Functional `Φ` -/

private lemma sum_inv_zmod_eq_zero {p : ℕ} [Fact p.Prime] (hp_odd : Odd p) :
    ∑ x : ZMod p, x⁻¹ = 0 := by
  have hp : p.Prime := Fact.out
  have h2ne : (2 : ZMod p) ≠ 0 := by
    intro h2
    have hd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h2)
    have := Nat.le_of_dvd (by decide) hd
    rcases hp_odd with ⟨r, hr⟩
    have := hp.two_le
    omega
  set S : ZMod p := ∑ x : ZMod p, x⁻¹
  have hneg : S = -S := by
    dsimp only [S]
    rw [← Finset.sum_neg_distrib]
    calc ∑ x : ZMod p, x⁻¹
        = ∑ x : ZMod p, (-x)⁻¹ :=
          (Equiv.sum_comp (Equiv.neg (ZMod p)) (fun x : ZMod p => x⁻¹)).symm
      _ = ∑ x : ZMod p, -x⁻¹ := Finset.sum_congr rfl fun _ _ => inv_neg
  have h2S : (2 : ZMod p) * S = 0 := by
    calc (2 : ZMod p) * S = S + S := by ring
      _ = -S + S := congrArg (· + S) hneg
      _ = 0 := neg_add_cancel S
  exact (mul_eq_zero.mp h2S).resolve_left h2ne

private lemma choose_pred_alt_zmod {p : ℕ} [Fact p.Prime] {k : ℕ} (hk : k < p) :
    ((p - 1).choose k : ZMod p) * (-1 : ZMod p) ^ k = 1 := by
  have h1 : ((p - 1).choose k : ZMod p) = (-1 : ZMod p) ^ k := by
    induction k with
    | zero => simp
    | succ r ih =>
      have hr : r < p := by omega
      have hpas : (p - 1).choose r + (p - 1).choose (r + 1) = p.choose (r + 1) := by
        obtain ⟨q, hq⟩ : ∃ q, p = q + 1 := ⟨p - 1, by have := (Fact.out : p.Prime).pos; omega⟩
        rw [hq]; exact (Nat.choose_succ_succ q r).symm
      have hdvd : p ∣ p.choose (r + 1) :=
        Nat.Prime.dvd_choose_self (Fact.out : p.Prime) (by omega) hk
      have hzero : (p.choose (r + 1) : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ p).mpr hdvd
      have hcast : ((p - 1).choose r : ZMod p) + ((p - 1).choose (r + 1) : ZMod p) = 0 := by
        rw [← Nat.cast_add, hpas, hzero]
      rw [ih hr] at hcast
      calc ((p - 1).choose (r + 1) : ZMod p)
          = -((-1 : ZMod p) ^ r) := eq_neg_of_add_eq_zero_right hcast
        _ = (-1 : ZMod p) ^ (r + 1) := by rw [pow_succ]; ring
  rw [h1, ← mul_pow]
  norm_num

private lemma Phi_middle_term_eq_zero {p : ℕ} [Fact p.Prime] (hp_odd : Odd p) (hp3 : p ≠ 3) :
    Phi ((X : Polynomial (ZMod p)) ^ (p - 1) * (1 - X ^ 3) ^ (p - 1) * (-(2 : Polynomial (ZMod p)) - X ^ 3)) = 0 := by
  have hp : p.Prime := Fact.out
  have h3ne : (3 : ZMod p) ≠ 0 := by
    intro h3
    have hd : p ∣ 3 := (ZMod.natCast_eq_zero_iff 3 p).mp (by simpa using h3)
    have := Nat.le_of_dvd (by decide) hd
    have := hp.two_le
    rcases hp_odd with ⟨r, hr⟩
    omega
  have hexp : (1 - (X : Polynomial (ZMod p)) ^ 3) ^ (p - 1) =
      ∑ i ∈ Finset.range p, (X : Polynomial (ZMod p)) ^ (3 * i) := by
    rw [sub_eq_add_neg, add_comm, add_pow]
    have hrange : p - 1 + 1 = p := by have := hp.pos; omega
    rw [hrange]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [Finset.mem_range] at hi
    rw [one_pow, mul_one, neg_pow, ← pow_mul, ← Polynomial.C_eq_natCast]
    have hneg1 : (-1 : Polynomial (ZMod p)) ^ i = C ((-1 : ZMod p) ^ i) := by
      simp [map_pow, map_neg, map_one]
    rw [hneg1]
    calc
      C ((-1 : ZMod p) ^ i) * X ^ (3 * i) * C (((p - 1).choose i : ℕ) : ZMod p)
          = C (((p - 1).choose i : ZMod p) * (-1 : ZMod p) ^ i) * X ^ (3 * i) := by
            rw [map_mul]; ring
      _ = C 1 * X ^ (3 * i) := by rw [choose_pred_alt_zmod hi]
      _ = X ^ (3 * i) := by simp
  rw [hexp]
  have hdist : (X : Polynomial (ZMod p)) ^ (p - 1) * (∑ i ∈ Finset.range p, X ^ (3 * i)) *
      (-(2 : Polynomial (ZMod p)) - X ^ 3) =
      C (-2 : ZMod p) * (∑ i ∈ Finset.range p, X ^ (p - 1 + 3 * i)) +
      C (-1 : ZMod p) * (∑ i ∈ Finset.range p, X ^ (p + 2 + 3 * i)) := by
    rw [Finset.mul_sum, Finset.sum_mul, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hp1 : p - 1 + 3 * i + 3 = p + 2 + 3 * i := by have := hp.pos; omega
    calc
      X ^ (p - 1) * X ^ (3 * i) * (-(2 : Polynomial (ZMod p)) - X ^ 3)
          = -(2 : Polynomial (ZMod p)) * (X ^ (p - 1) * X ^ (3 * i)) +
            (-1 : Polynomial (ZMod p)) * (X ^ (p - 1) * X ^ (3 * i) * X ^ 3) := by ring
      _ = C (-2 : ZMod p) * X ^ (p - 1 + 3 * i) + C (-1 : ZMod p) * X ^ (p + 2 + 3 * i) := by
            rw [← pow_add, ← pow_add, hp1]
            simp [map_neg, map_ofNat]
  rw [hdist, Phi_add, Phi_C_mul, Phi_C_mul, Phi_sum, Phi_sum]
  have hsum1 : ∑ i ∈ Finset.range p, Phi ((X : Polynomial (ZMod p)) ^ (p - 1 + 3 * i)) = 0 := by
    have h1 : ∀ i ∈ Finset.range p,
        Phi ((X : Polynomial (ZMod p)) ^ (p - 1 + 3 * i)) = ((3 : ZMod p) * (i : ZMod p))⁻¹ := by
      intro i _
      rw [Phi_X_pow]
      have heq : p - 1 + 3 * i + 1 = p + 3 * i := by have := hp.pos; omega
      rw [heq]; push_cast; simp
    rw [Finset.sum_congr rfl h1]
    have hbij : ∑ i ∈ Finset.range p, ((3 : ZMod p) * (i : ZMod p))⁻¹ = ∑ x : ZMod p, x⁻¹ := by
      refine Finset.sum_bij (fun i _ => (3 : ZMod p) * (i : ZMod p)) ?_ ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro a ha b hb hab
        rw [Finset.mem_range] at ha hb
        have hcast : (a : ZMod p) = (b : ZMod p) := mul_left_cancel₀ h3ne hab
        have hval := congrArg ZMod.val hcast
        simpa [ZMod.val_natCast, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] using hval
      · intro x _
        let y : ZMod p := (3 : ZMod p)⁻¹ * x
        refine ⟨y.val, Finset.mem_range.mpr (ZMod.val_lt y), ?_⟩
        rw [ZMod.natCast_zmod_val]
        dsimp only [y]
        rw [← mul_assoc, mul_inv_cancel₀ h3ne, one_mul]
      · intro _ _; rfl
    rw [hbij]
    exact sum_inv_zmod_eq_zero hp_odd
  have hsum2 : ∑ i ∈ Finset.range p, Phi ((X : Polynomial (ZMod p)) ^ (p + 2 + 3 * i)) = 0 := by
    have h1 : ∀ i ∈ Finset.range p,
        Phi ((X : Polynomial (ZMod p)) ^ (p + 2 + 3 * i)) = ((3 : ZMod p) * ((i : ZMod p) + 1))⁻¹ := by
      intro i _
      rw [Phi_X_pow]
      have heq : p + 2 + 3 * i + 1 = p + 3 * (i + 1) := by omega
      rw [heq]; push_cast; simp
    rw [Finset.sum_congr rfl h1]
    have hbij : ∑ i ∈ Finset.range p, ((3 : ZMod p) * ((i : ZMod p) + 1))⁻¹ = ∑ x : ZMod p, x⁻¹ := by
      refine Finset.sum_bij (fun i _ => (3 : ZMod p) * ((i : ZMod p) + 1)) ?_ ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro a ha b hb hab
        rw [Finset.mem_range] at ha hb
        have hcast1 : (a : ZMod p) + 1 = (b : ZMod p) + 1 := mul_left_cancel₀ h3ne hab
        have hcast : (a : ZMod p) = (b : ZMod p) := add_right_cancel hcast1
        have hval := congrArg ZMod.val hcast
        simpa [ZMod.val_natCast, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] using hval
      · intro x _
        let y : ZMod p := (3 : ZMod p)⁻¹ * x - 1
        refine ⟨y.val, Finset.mem_range.mpr (ZMod.val_lt y), ?_⟩
        rw [ZMod.natCast_zmod_val]
        dsimp only [y]
        rw [sub_add_cancel, ← mul_assoc, mul_inv_cancel₀ h3ne, one_mul]
      · intro _ _; rfl
    rw [hbij]
    exact sum_inv_zmod_eq_zero hp_odd
  rw [hsum1, hsum2, mul_zero, mul_zero, add_zero]

private lemma Phi_deriv_Gj_eq_zero {p j : ℕ} [Fact p.Prime]
    (hmod : p % 3 = 1) (hj_le : j ≤ (p - 1) / 2) (hj_ne : j ≠ (p - 1) / 3) :
    Phi (Polynomial.derivative ((X : Polynomial (ZMod p)) ^ (3 * p - 6 * j - 2) *
      (1 - X ^ 3) ^ (3 * j + 1))) = 0 := by
  have hp : p.Prime := Fact.out
  have hp2 : p ≠ 2 := by intro h; subst h; omega
  have hp_odd : Odd p := hp.odd_of_ne_two hp2
  set m := (p - 1) / 3
  set s := 3 * p - 6 * j - 2
  set D := 3 * j + 1
  set G : Polynomial (ZMod p) := X ^ s * (1 - X ^ 3) ^ D
  rw [Phi_derivative G]
  have heval1 : G.eval 1 = 0 := by
    simp [G, zero_pow (by omega : D ≠ 0)]
  rw [heval1, zero_sub, neg_eq_zero]
  -- Expand G = ∑ i ∈ range (D + 1), C (D.choose i * (-1)^i) * X ^ (s + 3 * i)
  have hG_exp : G = ∑ i ∈ Finset.range (D + 1),
      C ((D.choose i : ZMod p) * (-1 : ZMod p) ^ i) * X ^ (s + 3 * i) := by
    dsimp only [G]
    rw [sub_eq_add_neg, add_comm, add_pow, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [one_pow, mul_one, neg_pow, ← pow_mul, ← Polynomial.C_eq_natCast]
    have hneg1 : (-1 : Polynomial (ZMod p)) ^ i = C ((-1 : ZMod p) ^ i) := by
      simp [map_pow, map_neg, map_one]
    rw [hneg1, map_mul, pow_add]
    ring
  have hcoeff_G : ∀ k : ℕ, G.coeff k =
      ∑ i ∈ Finset.range (D + 1),
        if s + 3 * i = k then (D.choose i : ZMod p) * (-1 : ZMod p) ^ i else 0 := fun k => by
    rw [hG_exp, Polynomial.finsetSum_coeff]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    by_cases h : s + 3 * i = k
    · simp [h]
    · simp [h, Ne.symm h]
  have hdeg_le : G.natDegree + 1 ≤ s + 3 * D + 1 := by
    have h1 : G.natDegree ≤ s + 3 * D := by
      dsimp only [G]
      have hmul := Polynomial.natDegree_mul_le (p := (X : Polynomial (ZMod p)) ^ s) (q := (1 - X ^ 3) ^ D)
      have hx := Polynomial.natDegree_X_pow_le (R := ZMod p) s
      have hpow := Polynomial.natDegree_pow_le (p := (1 - (X : Polynomial (ZMod p)) ^ 3)) (n := D)
      have hsub : (1 - (X : Polynomial (ZMod p)) ^ 3).natDegree ≤ 3 := by
        rw [sub_eq_add_neg]
        have := Polynomial.natDegree_add_le (1 : Polynomial (ZMod p)) (-(X ^ 3))
        rw [Polynomial.natDegree_one, Polynomial.natDegree_neg] at this
        have hx3 := Polynomial.natDegree_X_pow_le (R := ZMod p) 3
        omega
      have hpow3 : ((1 - (X : Polynomial (ZMod p)) ^ 3) ^ D).natDegree ≤ 3 * D :=
        calc ((1 - (X : Polynomial (ZMod p)) ^ 3) ^ D).natDegree
            ≤ D * (1 - (X : Polynomial (ZMod p)) ^ 3).natDegree := hpow
          _ ≤ D * 3 := Nat.mul_le_mul_left D hsub
          _ = 3 * D := mul_comm D 3
      omega
    omega
  -- Extend range to B = s + 3 * D + 1
  set B := s + 3 * D + 1
  have hsum_ext : (∑ k ∈ Finset.range (G.natDegree + 1), if p ∣ k then G.coeff k else 0) =
      ∑ k ∈ Finset.range B, if p ∣ k then G.coeff k else 0 := by
    refine Finset.sum_subset (fun k hk => Finset.mem_range.mpr (by rw [Finset.mem_range] at hk; omega)) ?_
    intro k _ hnot
    rw [Finset.mem_range] at hnot
    have h0 : G.coeff k = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
    simp [h0]
  rw [hsum_ext]
  -- Swap sums over k and i!
  have hswap : (∑ k ∈ Finset.range B, if p ∣ k then G.coeff k else 0) =
      ∑ i ∈ Finset.range (D + 1),
        if p ∣ (s + 3 * i) then (D.choose i : ZMod p) * (-1 : ZMod p) ^ i else 0 := by
    have h1 : ∀ k ∈ Finset.range B, (if p ∣ k then G.coeff k else 0) =
        ∑ i ∈ Finset.range (D + 1),
          if p ∣ k ∧ s + 3 * i = k then (D.choose i : ZMod p) * (-1 : ZMod p) ^ i else 0 := by
      intro k _
      rw [hcoeff_G k]
      by_cases hpk : p ∣ k
      · rw [if_pos hpk]
        refine Finset.sum_congr rfl fun i _ => by simp [hpk]
      · rw [if_neg hpk]
        symm
        refine Finset.sum_eq_zero fun i _ => by simp [hpk]
    rw [Finset.sum_congr rfl h1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [Finset.mem_range] at hi
    rw [Finset.sum_eq_single (s + 3 * i)]
    · simp
    · intro k _ hk; simp [Ne.symm hk]
    · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot
  rw [hswap]
  by_cases hlt : j < m
  · -- Case 1: j < m => s + 3 * i is NEVER divisible by p for 0 ≤ i ≤ D!
    refine Finset.sum_eq_zero fun i hi => ?_
    rw [Finset.mem_range] at hi
    rw [if_neg]
    intro hdvd
    obtain ⟨c, hc⟩ := hdvd
    have h1 : s + 3 * i > p := by omega
    have h2 : s + 3 * i < 4 * p := by omega
    have hc_gt : 1 < c := by nlinarith
    have hc_lt : c < 4 := by nlinarith
    have hc_cases : c = 2 ∨ c = 3 := by omega
    rcases hc_cases with rfl | rfl <;> omega
  · -- Case 2: m < j ≤ (p - 1) / 2 => ONLY i1 = 2*(j - m) and i2 = p + 2*(j - m) survive, and cancel!
    have hgt : m < j := by omega
    set d := j - m
    set i1 := 2 * d
    set i2 := p + 2 * d
    have hi1_mem : i1 ∈ Finset.range (D + 1) := Finset.mem_range.mpr (by omega)
    have hi2_mem : i2 ∈ Finset.range (D + 1) := Finset.mem_range.mpr (by omega)
    have hne12 : i1 ≠ i2 := by have := hp.pos; omega
    have honly : ∀ i ∈ Finset.range (D + 1), p ∣ (s + 3 * i) ↔ i = i1 ∨ i = i2 := by
      intro i hi
      rw [Finset.mem_range] at hi
      constructor
      · rintro ⟨c, hc⟩
        have hlo : 1 ≤ s + 3 * i := by omega
        have hhi : s + 3 * i < 5 * p := by omega
        have hc_pos : 0 < c := by nlinarith
        have hc_lt : c < 5 := by nlinarith
        have hcc : c = 1 ∨ c = 2 ∨ c = 3 ∨ c = 4 := by omega
        rcases hcc with rfl | rfl | rfl | rfl
        · left; omega
        · omega
        · omega
        · right; omega
      · rintro (rfl | rfl)
        · exact ⟨1, by omega⟩
        · exact ⟨4, by omega⟩
    have hsub : ∑ i ∈ Finset.range (D + 1),
        (if p ∣ (s + 3 * i) then (D.choose i : ZMod p) * (-1 : ZMod p) ^ i else 0) =
        (D.choose i1 : ZMod p) * (-1 : ZMod p) ^ i1 +
        (D.choose i2 : ZMod p) * (-1 : ZMod p) ^ i2 := by
      have hpair : ({i1, i2} : Finset ℕ) ⊆ Finset.range (D + 1) := by
        intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl; exact hi1_mem; exact hi2_mem
      rw [← Finset.sum_subset hpair]
      · rw [Finset.sum_pair hne12, if_pos ((honly i1 hi1_mem).mpr (Or.inl rfl)),
          if_pos ((honly i2 hi2_mem).mpr (Or.inr rfl))]
      · intro i hi hnot
        rw [if_neg]
        intro hdiv
        rcases (honly i hi).mp hdiv with rfl | rfl <;> simp at hnot
    rw [hsub]
    -- Apply Lucas's theorem: D = p + 3*d, i1 = 0*p + 2*d, i2 = 1*p + 2*d (with 2*d < 3*d < p)
    have h3d_lt : 3 * d < p := by omega
    have h2d_lt : 2 * d < p := by omega
    have hD_mod : D % p = 3 * d := by
      have hDeq : D = 3 * d + p * 1 := by omega
      rw [hDeq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h3d_lt]
    have hD_div : D / p = 1 := by
      have hDeq : D = 3 * d + p * 1 := by omega
      rw [hDeq, Nat.add_mul_div_left _ _ hp.pos, Nat.div_eq_of_lt h3d_lt, zero_add]
    have hl1 : (D.choose i1 : ZMod p) = ((3 * d).choose (2 * d) : ZMod p) := by
      have hmod_l := Choose.choose_modEq_choose_mod_mul_choose_div_nat (p := p) (n := D) (k := i1)
      rw [hD_mod, hD_div, Nat.mod_eq_of_lt h2d_lt, Nat.div_eq_of_lt h2d_lt, Nat.choose_zero_right, mul_one] at hmod_l
      exact (ZMod.natCast_eq_natCast_iff _ _ p).mpr hmod_l
    have hl2 : (D.choose i2 : ZMod p) = ((3 * d).choose (2 * d) : ZMod p) := by
      have hmod_l := Choose.choose_modEq_choose_mod_mul_choose_div_nat (p := p) (n := D) (k := i2)
      have hi2_mod : i2 % p = 2 * d := by
        have : i2 = 2 * d + p * 1 := by omega
        rw [this, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h2d_lt]
      have hi2_div : i2 / p = 1 := by
        have : i2 = 2 * d + p * 1 := by omega
        rw [this, Nat.add_mul_div_left _ _ hp.pos, Nat.div_eq_of_lt h2d_lt, zero_add]
      rw [hD_mod, hD_div, hi2_mod, hi2_div, Nat.choose_self, mul_one] at hmod_l
      exact (ZMod.natCast_eq_natCast_iff _ _ p).mpr hmod_l
    have hsign1 : (-1 : ZMod p) ^ i1 = 1 := by
      dsimp only [i1]; rw [pow_mul]; norm_num
    have hsign2 : (-1 : ZMod p) ^ i2 = -1 := by
      dsimp only [i2]; rw [pow_add, hp_odd.neg_one_pow, pow_mul]; norm_num
    rw [hl1, hl2, hsign1, hsign2]
    ring

private lemma deriv_Gj_eq {p j : ℕ} [Fact p.Prime] (hp_odd : Odd p) (hj : j ≤ (p - 1) / 2) :
    Polynomial.derivative ((X : Polynomial (ZMod p)) ^ (3 * p - 6 * j - 2) *
      (1 - X ^ 3) ^ (3 * j + 1)) =
      C ((3 * j + 1 : ℕ) : ZMod p) *
        (X ^ (6 * ((p - 1) / 2 - j)) * (1 - X ^ 3) ^ (3 * j) * (-(2 : Polynomial (ZMod p)) - X ^ 3)) := by
  have hp : p.Prime := Fact.out
  set N := (p - 1) / 2
  have h2N : 2 * N + 1 = p := by rcases hp_odd with ⟨r, rfl⟩; omega
  have hs_pos : 1 ≤ 3 * p - 6 * j - 2 := by omega
  have hs_sub : 3 * p - 6 * j - 2 - 1 = 6 * (N - j) := by omega
  have hs_eq : 3 * p - 6 * j - 2 = 6 * (N - j) + 1 := by omega
  rw [Polynomial.derivative_mul, Polynomial.derivative_X_pow, Polynomial.derivative_pow,
    Polynomial.derivative_sub, Polynomial.derivative_one, Polynomial.derivative_X_pow]
  rw [hs_sub, hs_eq]
  have hcz : ((6 * (N - j) + 1 : ℕ) : ZMod p) = -2 * ((3 * j + 1 : ℕ) : ZMod p) := by
    have hnat : 6 * (N - j) + 1 + 2 * (3 * j + 1) = 3 * p := by omega
    have h0 : ((6 * (N - j) + 1 : ℕ) : ZMod p) + (2 : ZMod p) * ((3 * j + 1 : ℕ) : ZMod p) = 0 := by
      have h1 : ((6 * (N - j) + 1 + 2 * (3 * j + 1) : ℕ) : ZMod p) = 0 := by
        rw [hnat]; push_cast; simp
      simpa [Nat.cast_add, Nat.cast_mul] using h1
    calc ((6 * (N - j) + 1 : ℕ) : ZMod p)
        = -((2 : ZMod p) * ((3 * j + 1 : ℕ) : ZMod p)) := eq_neg_of_add_eq_zero_left h0
      _ = -2 * ((3 * j + 1 : ℕ) : ZMod p) := by ring
  have hCneg2 : C (-2 * ((3 * j + 1 : ℕ) : ZMod p)) =
      -(2 : Polynomial (ZMod p)) * C ((3 * j + 1 : ℕ) : ZMod p) := by
    rw [map_mul, map_neg, map_ofNat]
  have hC3 : C ((3 : ℕ) : ZMod p) = (3 : Polynomial (ZMod p)) := by simp [map_ofNat]
  rw [hcz, hCneg2, hC3, Nat.add_sub_cancel, show (3 : ℕ) - 1 = 2 by rfl]
  have hpow_split1 : (1 - (X : Polynomial (ZMod p)) ^ 3) ^ (3 * j + 1) =
      (1 - X ^ 3) ^ (3 * j) * (1 - X ^ 3) := pow_succ _ _
  have hpow_split2 : (X : Polynomial (ZMod p)) ^ (6 * (N - j) + 1) =
      X ^ (6 * (N - j)) * X := pow_succ _ _
  rw [hpow_split1, hpow_split2, zero_sub]
  ring

private lemma sum_J_eq_zero {p : ℕ} [Fact p.Prime] (hmod : p % 3 = 1) :
    ∑ k ∈ (Finset.range ((p - 1) / 2 + 1)).erase ((p - 1) / 3),
      (((p - 1) / 2).choose k : ZMod p) * (-4 : ZMod p) ^ k * ((3 * k + 1 : ℕ) : ZMod p)⁻¹ = 0 := by
  have hp : p.Prime := Fact.out
  have hp2 : p ≠ 2 := by intro h; subst h; omega
  have hp3 : p ≠ 3 := by intro h; subst h; omega
  have hp_odd : Odd p := hp.odd_of_ne_two hp2
  have h3ne : (3 : ZMod p) ≠ 0 := by
    intro h3
    have hd : p ∣ 3 := (ZMod.natCast_eq_zero_iff 3 p).mp (by simpa using h3)
    have := Nat.le_of_dvd (by decide) hd
    have := hp.two_le
    omega
  set N := (p - 1) / 2
  set m := (p - 1) / 3
  have h2N : 2 * N + 1 = p := by rcases hp_odd with ⟨r, rfl⟩; omega
  have hm_mem : m ∈ Finset.range (N + 1) := Finset.mem_range.mpr (by omega)
  -- Core polynomial identity in Polynomial (ZMod p)
  have hbase : (4 : Polynomial (ZMod p)) * (1 - X ^ 3) ^ 3 - 27 * X ^ 6 =
      (1 - 4 * X ^ 3) * (-(2 : Polynomial (ZMod p)) - X ^ 3) ^ 2 := by ring
  have hfrob : (-(2 : Polynomial (ZMod p)) - X ^ 3) ^ p = -(2 : Polynomial (ZMod p)) - X ^ (3 * p) := by
    rw [sub_eq_add_neg, add_pow_char, neg_pow (2 : Polynomial (ZMod p)),
      neg_pow ((X : Polynomial (ZMod p)) ^ 3), hp_odd.neg_one_pow, ← pow_mul]
    have h2p : (2 : Polynomial (ZMod p)) ^ p = 2 := by
      have h2eq : (2 : Polynomial (ZMod p)) = 1 + 1 := by norm_num
      rw [h2eq, add_pow_char, one_pow]
    rw [h2p]; ring
  have hpoly_id : ((4 : Polynomial (ZMod p)) * (1 - X ^ 3) ^ 3 - 27 * X ^ 6) ^ N *
      (-(2 : Polynomial (ZMod p)) - X ^ 3) =
      C (-2 : ZMod p) * (1 - 4 * X ^ 3) ^ N +
      C (-1 : ZMod p) * (X ^ (3 * p) * (1 - 4 * X ^ 3) ^ N) := by
    calc
      ((4 : Polynomial (ZMod p)) * (1 - X ^ 3) ^ 3 - 27 * X ^ 6) ^ N *
          (-(2 : Polynomial (ZMod p)) - X ^ 3)
          = ((1 - 4 * X ^ 3) * (-(2 : Polynomial (ZMod p)) - X ^ 3) ^ 2) ^ N *
              (-(2 : Polynomial (ZMod p)) - X ^ 3) := by rw [hbase]
      _ = (1 - 4 * X ^ 3) ^ N * (-(2 : Polynomial (ZMod p)) - X ^ 3) ^ (2 * N + 1) := by
            rw [mul_pow, ← pow_mul, pow_succ]; ring
      _ = (1 - 4 * X ^ 3) ^ N * (-(2 : Polynomial (ZMod p)) - X ^ (3 * p)) := by rw [h2N, hfrob]
      _ = C (-2 : ZMod p) * (1 - 4 * X ^ 3) ^ N +
          C (-1 : ZMod p) * (X ^ (3 * p) * (1 - 4 * X ^ 3) ^ N) := by
            simp [map_neg, map_ofNat]; ring
  -- Evaluate Phi on RHS = -3 * J
  set J := ∑ k ∈ (Finset.range (N + 1)).erase m,
      (N.choose k : ZMod p) * (-4 : ZMod p) ^ k * ((3 * k + 1 : ℕ) : ZMod p)⁻¹
  have hPhi_14 : Phi ((1 - (4 : Polynomial (ZMod p)) * X ^ 3) ^ N) = J := by
    rw [sub_eq_add_neg, add_comm, add_pow, Phi_sum]
    have hterm : ∀ k ∈ Finset.range (N + 1),
        Phi ((-((4 : Polynomial (ZMod p)) * X ^ 3)) ^ k * (1 : Polynomial (ZMod p)) ^ (N - k) *
          (N.choose k : Polynomial (ZMod p))) =
        (N.choose k : ZMod p) * (-4 : ZMod p) ^ k * ((3 * k + 1 : ℕ) : ZMod p)⁻¹ := by
      intro k _
      rw [one_pow, mul_one]
      have hrew : (-((4 : Polynomial (ZMod p)) * X ^ 3)) ^ k * (N.choose k : Polynomial (ZMod p)) =
          C ((N.choose k : ZMod p) * (-4 : ZMod p) ^ k) * X ^ (3 * k) := by
        have hneg4 : (-(4 : Polynomial (ZMod p)) * X ^ 3) = C (-4 : ZMod p) * X ^ 3 := by
          simp [map_neg, map_ofNat]
        rw [show -((4 : Polynomial (ZMod p)) * X ^ 3) = -(4 : Polynomial (ZMod p)) * X ^ 3 by ring,
          hneg4, mul_pow, ← map_pow, ← pow_mul, ← Polynomial.C_eq_natCast, map_mul]
        ring
      rw [hrew, Phi_C_mul, Phi_X_pow]
    rw [Finset.sum_congr rfl hterm]
    rw [← Finset.add_sum_erase _ _ hm_mem]
    have hm_zero : ((3 * m + 1 : ℕ) : ZMod p)⁻¹ = 0 := by
      have : 3 * m + 1 = p := by omega
      rw [this, ZMod.natCast_self, inv_zero]
    rw [hm_zero, mul_zero, zero_add]
  have hPhi_RHS : Phi (C (-2 : ZMod p) * (1 - 4 * X ^ 3) ^ N +
      C (-1 : ZMod p) * (X ^ (3 * p) * (1 - 4 * X ^ 3) ^ N)) = -3 * J := by
    rw [Phi_add, Phi_C_mul, Phi_C_mul, Phi_X_pow_mul_p 3, hPhi_14]
    ring
  -- Evaluate Phi on LHS = 0!
  have hPhi_LHS : Phi (((4 : Polynomial (ZMod p)) * (1 - X ^ 3) ^ 3 - 27 * X ^ 6) ^ N *
      (-(2 : Polynomial (ZMod p)) - X ^ 3)) = 0 := by
    rw [sub_eq_add_neg, add_pow, Finset.sum_mul, Phi_sum]
    refine Finset.sum_eq_zero fun j hj => ?_
    rw [Finset.mem_range] at hj
    have hj_le : j ≤ N := by omega
    have hterm_eq : ((4 : Polynomial (ZMod p)) * (1 - X ^ 3) ^ 3) ^ j *
        (-(27 * X ^ 6)) ^ (N - j) * (N.choose j : Polynomial (ZMod p)) *
        (-(2 : Polynomial (ZMod p)) - X ^ 3) =
        C ((N.choose j : ZMod p) * (4 : ZMod p) ^ j * (-27 : ZMod p) ^ (N - j)) *
          (X ^ (6 * (N - j)) * (1 - X ^ 3) ^ (3 * j) * (-(2 : Polynomial (ZMod p)) - X ^ 3)) := by
      have h4C : (4 : Polynomial (ZMod p)) = C (4 : ZMod p) := by simp [map_ofNat]
      have h27C : -(27 * (X : Polynomial (ZMod p)) ^ 6) = C (-27 : ZMod p) * X ^ 6 := by
        simp [map_neg, map_ofNat]
      rw [h4C, h27C, mul_pow, mul_pow, ← pow_mul, ← pow_mul, ← map_pow, ← map_pow,
        ← Polynomial.C_eq_natCast, map_mul, map_mul]
      ring
    rw [hterm_eq, Phi_C_mul]
    by_cases hjm : j = m
    · subst hjm
      have h6 : 6 * (N - m) = p - 1 := by omega
      have h3m_eq : 3 * m = p - 1 := by omega
      rw [h6, h3m_eq, Phi_middle_term_eq_zero hp_odd hp3, mul_zero]
    · have h3j1_ne0 : ((3 * j + 1 : ℕ) : ZMod p) ≠ 0 := by
        intro h0
        have hd : p ∣ (3 * j + 1) := (ZMod.natCast_eq_zero_iff _ p).mp h0
        obtain ⟨c, hc⟩ := hd
        have hlt2p : 3 * j + 1 < 2 * p := by omega
        have hc_lt : c < 2 := by nlinarith
        have : c = 0 ∨ c = 1 := by omega
        rcases this with rfl | rfl <;> omega
      have hderiv := deriv_Gj_eq (p := p) (j := j) hp_odd hj_le
      have hpull : (X : Polynomial (ZMod p)) ^ (6 * (N - j)) * (1 - X ^ 3) ^ (3 * j) *
          (-(2 : Polynomial (ZMod p)) - X ^ 3) =
          C (((3 * j + 1 : ℕ) : ZMod p)⁻¹) *
            Polynomial.derivative ((X : Polynomial (ZMod p)) ^ (3 * p - 6 * j - 2) *
              (1 - X ^ 3) ^ (3 * j + 1)) := by
        rw [hderiv, ← mul_assoc, ← map_mul, inv_mul_cancel₀ h3j1_ne0, map_one, one_mul]
      rw [hpull, Phi_C_mul, Phi_deriv_Gj_eq_zero hmod hj_le hjm, mul_zero, mul_zero]
  have h3J : (-3 : ZMod p) * J = 0 := by
    rw [← hPhi_RHS, ← hpoly_id, hPhi_LHS]
  have hneg3_ne0 : (-3 : ZMod p) ≠ 0 := neg_ne_zero.mpr h3ne
  exact (mul_eq_zero.mp h3J).resolve_left hneg3_ne0

/-! ### Part 6: Main Theorem `OeisA208425.conjecture_2` -/

/--
**Main Theorem (`[CLASS-A]` Full Kernel-Verified Proof of `OeisA208425.conjecture_2`):**
For any prime `p ≡ 1 (mod 3)`,
`∑_{k=0}^{p-1} a(k) ≡ C(2(p-1)/3, (p-1)/3) (mod p^2)`.
-/
theorem conjecture_2 (p : ℕ) (hp : p.Prime) (hmod : p % 3 = 1) :
    (∑ k ∈ Finset.range p, a k) % (p ^ 2) =
      ((2 * (p - 1) / 3).choose ((p - 1) / 3)) % (p ^ 2) := by
  have : Fact p.Prime := ⟨hp⟩
  have hp2 : p ≠ 2 := by intro h; subst h; omega
  have hp_odd : Odd p := hp.odd_of_ne_two hp2
  set N := (p - 1) / 2
  set m := (p - 1) / 3
  have hm_mem : m ∈ Finset.range (N + 1) := Finset.mem_range.mpr (by omega)
  have h2m_eq : 2 * (p - 1) / 3 = 2 * m := by omega
  rw [h2m_eq]
  change (∑ k ∈ Finset.range p, a k) ≡ (2 * m).choose m [MOD p ^ 2]
  rw [sum_a_eq_sum_half hp.one_le, ← Finset.add_sum_erase _ _ hm_mem]
  have hmain : termT p m ≡ (2 * m).choose m [MOD p ^ 2] := main_term_modEq_sq hp hmod
  -- Show p^2 divides the sum of all off-diagonal terms k ≠ m
  have hoff_dvd_p : ∀ k ∈ (Finset.range (N + 1)).erase m, p ∣ termT p k := by
    intro k hk
    have hkne : k ≠ m := (Finset.mem_erase.mp hk).1
    have hklt : k < N + 1 := Finset.mem_range.mp (Finset.mem_erase.mp hk).2
    have h2k : 2 * k < p := by omega
    have h3k1 : 3 * k + 1 ≠ p := by omega
    exact (termT_dvd_and_quot_zmod h2k h3k1).1
  have hoff_eq : ∑ k ∈ (Finset.range (N + 1)).erase m, termT p k =
      p * ∑ k ∈ (Finset.range (N + 1)).erase m, termT p k / p := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk => (Nat.mul_div_cancel' (hoff_dvd_p k hk)).symm
  have hquot_dvd : p ∣ ∑ k ∈ (Finset.range (N + 1)).erase m, termT p k / p := by
    rw [← ZMod.natCast_eq_zero_iff]
    push_cast
    have hterm : ∀ k ∈ (Finset.range (N + 1)).erase m,
        ((termT p k / p : ℕ) : ZMod p) =
          (N.choose k : ZMod p) * (-4 : ZMod p) ^ k * ((3 * k + 1 : ℕ) : ZMod p)⁻¹ := by
      intro k hk
      have hkne : k ≠ m := (Finset.mem_erase.mp hk).1
      have hklt : k < N + 1 := Finset.mem_range.mp (Finset.mem_erase.mp hk).2
      have h2k : 2 * k < p := by omega
      have h3k1 : 3 * k + 1 ≠ p := by omega
      rw [(termT_dvd_and_quot_zmod h2k h3k1).2, centralBinom_eq_half_choose_zmod hp_odd k (by omega)]
      ring
    rw [Finset.sum_congr rfl hterm]
    exact sum_J_eq_zero hmod
  have hoff_dvd_sq : p ^ 2 ∣ ∑ k ∈ (Finset.range (N + 1)).erase m, termT p k := by
    rw [hoff_eq, pow_two]
    exact Nat.mul_dvd_mul_left p hquot_dvd
  have hoff_mod : (∑ k ∈ (Finset.range (N + 1)).erase m, termT p k) ≡ 0 [MOD p ^ 2] :=
    Nat.modEq_zero_iff_dvd.mpr hoff_dvd_sq
  simpa [add_zero] using hmain.add hoff_mod

end OeisA208425C2

#print axioms OeisA208425C2.conjecture_2
