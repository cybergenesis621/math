module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Algebra.Polynomial.Degree.Lemmas
public import Mathlib.Algebra.CharP.Lemmas
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Data.Nat.Choose.Dvd
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Data.Rat.Defs
public import Mathlib.Data.Rat.Lemmas
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Kernel-Verified Proof of `OeisA208425.conjecture_3` (Zhi-Wei Sun, 2016)

Upstream target (`FormalConjectures/OEIS/208425.lean`):
  `theorem OeisA208425.conjecture_3 (p : ℕ) (hp : p.Prime) (hmod : p % 3 = 2) :`
  `  ((∑ k ∈ Finset.range p, (a k : ℚ)) -`
  `    (2 * p : ℚ) / ((2 * (p + 1) / 3).choose ((p + 1) / 3) : ℚ)).num % (p ^ 2 : ℤ) = 0`

where `a n = ∑ k ∈ Finset.range (n + 1), n.choose k * (n - k).choose k * (n + k).choose k`.

## Proof Overview (100% elementary, zero placeholders, zero `p`-adic analysis)
- **`p = 2`:** Direct arithmetic: `a 0 + a 1 = 2`, `2 * 2 / C(2, 1) = 2`, difference is `0`.
- **`p ≥ 5` (`p ≡ 2 mod 3`, `N = (p - 1)/2`, `m = (p + 1)/3` even, `3m = p + 1`, `B = C(2m, m)` coprime to `p`):**
  1. **Exact Hockey-Stick Reduction (`ℕ`):**
     `∑_{n < p} a(n) = ∑_{k ≤ N} T(p, k)` with `p ∣ T(p, k)` for ALL `0 ≤ k ≤ N` (since `3k + 1 ≠ p`),
     and `((∑ a(n)) / p : ZMod p) = I_N := ∑_{k ≤ N} C(N, k) (-4)^k (3k + 1)⁻¹`.
  2. **Denominator Clearing (`ℚ → ℤ → ZMod p`):**
     Since `Nat.Coprime (p ^ 2) B`, the theorem reduces to `(B : ZMod p) * I_N = 2` in `ZMod p`.
  3. **Laurent-Frobenius Antiderivative `Φ` + Exact `Polynomial ℤ` `[X^(2p)]` Extraction:**
     Applying `Φ` to `(4(1 - X^3)^3 - 27 X^6)^N (-2 - X^3) = -2(1 - 4 X^3)^N - X^(3p)(1 - 4 X^3)^N`
     gives `3 * I_N = H_p.coeff (2p)` (since `k = 2p` is the ONLY multiple of `p` with `k ≡ 1 mod 3` below `5p`).
     Clearing denominators by `M = ∏_{j ≤ N} (3j + 1)` gives the exact `Polynomial ℤ` differential equation
     `X * H_Z' - 3p * H_Z = M * X * (1 - 4 X^3)^N * (-2 - X^3)^p`, whose `[X^(2p)]` coefficient
     divides cleanly by `-p` in `ℤ` and reduces mod `p` to
     `3 * I_N = -2^m * ∑_{k ≤ N} C(N, k) 8^k (k + m)⁻¹`.
  4. **Pure `Polynomial (ZMod p)` Antiderivative Chain:**
     Using `eq_of_deriv_eq_of_deg_lt_p` and the degree-`p` involution `R_poly(X) = ∑ C(m-1,j)/(m+j) X^(m+j) (1-X)^(p-m-j)`:
     - `2 * B_poly(2⁻¹) = B_poly(1)` and `R_poly = B_poly - B_poly(1) * X^p` ⇒ `P_poly(1) = 0`.
     - `Q_poly(1 + 2X) - Q_poly(1) = 2 * 4^(m-1) * P_poly(X)` ⇒ `Q_poly(3) = Q_poly(1)`.
     - `S_poly(a^2) = 2 * a * Q_poly(a)` (by `2(N+j+1) ≡ 2j+1` and `a^p = a`) ⇒ `S_poly(9) - S_poly(1) = 2 * S_poly(1)`.
     - `S_poly(1 + 8X) - S_poly(1) = 8^m * T_poly(X)` ⇒ `8^m * ∑ C(N,k) 8^k / (k+m) = 2 * S_poly(1)`.
     - Elementary Beta induction: `S_poly(1) = -(m-1)! N! / (N+m)!`.
     - Product congruence `(2m)! N! = 4^m m! (N+m)!` in `ZMod p` + `3m = p + 1 ≡ 1` closes `(B : ZMod p) * I_N = 2`.
-/

@[expose] public section

namespace OeisA208425

/-- Expansion of $\sum_{n \ge 0} \frac{(3n)!}{n!^3} \frac{x^{2n}}{(1-x)^{3n+1}}$, given by
$a(n) = \sum_{k=0}^n \binom{n}{k} \binom{n-k}{k} \binom{n+k}{k}$. -/
def a (n : ℕ) : ℕ :=
  ∑ k ∈ Finset.range (n + 1), n.choose k * (n - k).choose k * (n + k).choose k

end OeisA208425

namespace OeisA208425C3

open OeisA208425 Polynomial

/-! ### Part 1: Exact Hockey-Stick Identity & `ZMod p` Term Quotients (Shared Core) -/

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
    rw [show n - k - k = n - 2 * k by omega] at h2
    rw [show n + k - k = n by omega] at h3
    rw [show 3 * k - k = 2 * k by omega] at h4
    rw [show 2 * k - k = k by omega] at h5
    rw [show n + k - 3 * k = n - 2 * k by omega] at h6
    set M := k.factorial ^ 3 * (n - 2 * k).factorial * (n - k).factorial *
      n.factorial * (3 * k).factorial * (2 * k).factorial
    have hM_pos : 0 < M := by dsimp only [M]; positivity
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
  · rw [Nat.choose_eq_zero_of_lt (by omega : n - k < k),
      Nat.choose_eq_zero_of_lt (by omega : n + k < 3 * k)]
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
    intro k hk; rw [Finset.mem_range] at hk ⊢; omega
  symm
  refine Finset.sum_subset hsub fun k _ hnot => ?_
  rw [Finset.mem_range] at hnot
  exact termT_eq_zero_of_gt_half p k (by omega)

private lemma prod_Icc_eq_factorial (m : ℕ) : ∏ j ∈ Finset.Icc 1 m, j = m.factorial := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hsplit : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hsplit, Finset.prod_insert (by simp), ih, Nat.factorial_succ]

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
      rw [show p + (k + 1) = (p + k) + 1 by omega, Nat.factorial_succ, ih]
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
      rw [show p - 1 - r = (p - 1 - (r + 1)) + 1 by omega, Nat.factorial_succ]
    rw [ih hr', hstep]
    push_cast
    have hcast_sub : ((p - 1 - r : ℕ) : ZMod p) = -((r + 1 : ℕ) : ZMod p) := by
      have hle : r + 1 ≤ p := by omega
      rw [show p - 1 - r = p - (r + 1) by omega, Nat.cast_sub hle, ZMod.natCast_self, zero_sub]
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
  have heq := termT_mul_fact_eq hp.one_le hk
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
  have hneg_even : (-1 : ZMod p) ^ (2 * k) = 1 := by rw [pow_mul]; norm_num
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
  have hk_ne0 : (k.factorial : ZMod p) ≠ 0 :=
    fun h0 => hk_fac_ndvd ((ZMod.natCast_eq_zero_iff _ p).mp h0)
  have hsub_ne0 : ((p - 1 - 2 * k).factorial : ZMod p) ≠ 0 :=
    fun h0 => hsub_fac_ndvd ((ZMod.natCast_eq_zero_iff _ p).mp h0)
  have h3k1_ne0 : ((3 * k + 1 : ℕ) : ZMod p) ≠ 0 :=
    fun h0 => h3k1_ndvd ((ZMod.natCast_eq_zero_iff _ p).mp h0)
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

/-! ### Part 2: Formal Antiderivative Functional `Φ` and `Polynomial (ZMod p)` Core -/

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
    rw [Finset.sum_range_succ']; ring
  have hfilter_shift : (∑ k ∈ Finset.range (B + 1), if p ∣ k then G.coeff k else 0) =
      G.coeff 0 + ∑ d ∈ Finset.range B, if p ∣ (d + 1) then G.coeff (d + 1) else 0 := by
    rw [Finset.sum_range_succ']
    simp only [dvd_zero, ↓reduceIte]
    ring
  have hfilter_B : (∑ k ∈ Finset.range (B + 1), if p ∣ k then G.coeff k else 0) =
      ∑ k ∈ Finset.range B, if p ∣ k then G.coeff k else 0 := by
    rw [Finset.sum_range_succ, htop0]; simp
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

private lemma choose_pred_alt_zmod {p : ℕ} [Fact p.Prime] {k : ℕ} (hk : k < p) :
    ((p - 1).choose k : ZMod p) = (-1 : ZMod p) ^ k := by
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

private lemma choose_p_div_p_zmod {p r : ℕ} [Fact p.Prime] (hr1 : 1 ≤ r) (hrp : r < p) :
    ((p.choose r / p : ℕ) : ZMod p) = (-1 : ZMod p) ^ (r - 1) * (r : ZMod p)⁻¹ := by
  have hp : p.Prime := Fact.out
  have hdvd : p ∣ p.choose r := hp.dvd_choose_self (by omega) hrp
  have hmul : r * p.choose r = p * (p - 1).choose (r - 1) := by
    have h := Nat.add_one_mul_choose_eq (p - 1) (r - 1)
    rw [show p - 1 + 1 = p by omega, show r - 1 + 1 = r by omega] at h
    linarith
  have hcancel : r * (p.choose r / p) = (p - 1).choose (r - 1) := by
    apply Nat.eq_of_mul_eq_mul_left hp.pos
    calc p * (r * (p.choose r / p))
        = r * (p * (p.choose r / p)) := by ring
      _ = r * p.choose r := by rw [Nat.mul_div_cancel' hdvd]
      _ = p * (p - 1).choose (r - 1) := hmul
  have hcast := congrArg (fun x : ℕ => (x : ZMod p)) hcancel
  push_cast at hcast
  rw [choose_pred_alt_zmod (by omega : r - 1 < p)] at hcast
  have hr_ne0 : (r : ZMod p) ≠ 0 := by
    intro h0
    have hd : p ∣ r := (ZMod.natCast_eq_zero_iff r p).mp h0
    have := Nat.le_of_dvd (by omega) hd
    omega
  calc ((p.choose r / p : ℕ) : ZMod p)
      = (r : ZMod p)⁻¹ * ((r : ZMod p) * ((p.choose r / p : ℕ) : ZMod p)) := by
        rw [← mul_assoc, inv_mul_cancel₀ hr_ne0, one_mul]
    _ = (r : ZMod p)⁻¹ * (-1 : ZMod p) ^ (r - 1) := by rw [hcast]
    _ = (-1 : ZMod p) ^ (r - 1) * (r : ZMod p)⁻¹ := mul_comm _ _

/-! ### Part 3: Reduction `3 * I_N = -2^m * ∑ C(N, k) 8^k / (k + m)` via `Φ` and `Polynomial ℤ` -/

private lemma deriv_Gj_zmod {p j : ℕ} [Fact p.Prime] (hp_odd : Odd p) (hj : j ≤ (p - 1) / 2) :
    Polynomial.derivative ((X : Polynomial (ZMod p)) ^ (3 * p - 6 * j - 2) *
      (1 - X ^ 3) ^ (3 * j + 1)) =
      C ((3 * j + 1 : ℕ) : ZMod p) *
        (X ^ (6 * ((p - 1) / 2 - j)) * (1 - X ^ 3) ^ (3 * j) * (-(2 : Polynomial (ZMod p)) - X ^ 3)) := by
  set N := (p - 1) / 2
  have h2N : 2 * N + 1 = p := by rcases hp_odd with ⟨r, rfl⟩; omega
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

private lemma Phi_deriv_Gj_mod2 {p j : ℕ} [Fact p.Prime]
    (hmod : p % 3 = 2) (hp5 : 5 ≤ p) (hj : j ≤ (p - 1) / 2) :
    Phi (Polynomial.derivative ((X : Polynomial (ZMod p)) ^ (3 * p - 6 * j - 2) *
      (1 - X ^ 3) ^ (3 * j + 1))) =
      -((X : Polynomial (ZMod p)) ^ (3 * p - 6 * j - 2) *
        (1 - X ^ 3) ^ (3 * j + 1)).coeff (2 * p) := by
  set s := 3 * p - 6 * j - 2
  set D := 3 * j + 1
  set G : Polynomial (ZMod p) := X ^ s * (1 - X ^ 3) ^ D
  rw [Phi_derivative G]
  have heval1 : G.eval 1 = 0 := by simp [G, zero_pow (by omega : D ≠ 0)]
  rw [heval1, zero_sub]
  congr 1
  -- Show every nonzero coefficient of G has degree k ≡ 1 (mod 3) and 1 ≤ k < 5 * p,
  -- so the ONLY multiple of p with G.coeff k ≠ 0 is k = 2 * p!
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
  have hcoeff_mod3 : ∀ k : ℕ, G.coeff k ≠ 0 → k % 3 = 1 ∧ 1 ≤ k ∧ k < 5 * p := by
    intro k hk
    rw [hG_exp, Polynomial.finsetSum_coeff] at hk
    by_contra hnot
    apply hk
    refine Finset.sum_eq_zero fun i hi => ?_
    rw [Finset.mem_range] at hi
    rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    have hne : k ≠ s + 3 * i := by
      intro heq
      apply hnot
      refine ⟨?_, ?_, ?_⟩ <;> omega
    simp [hne]
  set B := max (G.natDegree + 1) (2 * p + 1)
  have hsum_ext : (∑ k ∈ Finset.range (G.natDegree + 1), if p ∣ k then G.coeff k else 0) =
      ∑ k ∈ Finset.range B, if p ∣ k then G.coeff k else 0 := by
    refine Finset.sum_subset (fun k hk => Finset.mem_range.mpr (by rw [Finset.mem_range] at hk; omega)) ?_
    intro k _ hnot
    rw [Finset.mem_range] at hnot
    have h0 : G.coeff k = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
    simp [h0]
  rw [hsum_ext]
  rw [Finset.sum_eq_single (2 * p)]
  · simp
  · intro k _ hkne
    by_cases hdvd : p ∣ k
    · rw [if_pos hdvd]
      by_contra hnz
      have ⟨hkm3, hk1, hk5⟩ := hcoeff_mod3 k hnz
      obtain ⟨c, hc⟩ := hdvd
      have hc_pos : 0 < c := by nlinarith
      have hc_lt : c < 5 := by nlinarith
      have : c = 1 ∨ c = 2 ∨ c = 3 ∨ c = 4 := by omega
      rcases this with rfl | rfl | rfl | rfl <;> omega
    · rw [if_neg hdvd]
  · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot

private lemma deriv_Gj_int {p j : ℕ} (hp_odd : Odd p) (hj : j ≤ (p - 1) / 2) :
    (X : Polynomial ℤ) * Polynomial.derivative ((X : Polynomial ℤ) ^ (3 * p - 6 * j - 2) *
        (1 - X ^ 3) ^ (3 * j + 1)) -
      C (3 * p : ℤ) * ((X : Polynomial ℤ) ^ (3 * p - 6 * j - 2) * (1 - X ^ 3) ^ (3 * j + 1)) =
      C ((3 * j + 1 : ℕ) : ℤ) *
        (X ^ (6 * ((p - 1) / 2 - j) + 1) * (1 - X ^ 3) ^ (3 * j) * (-(2 : Polynomial ℤ) - X ^ 3)) := by
  set N := (p - 1) / 2
  have h2N : 2 * N + 1 = p := by rcases hp_odd with ⟨r, rfl⟩; omega
  have hs_sub : 3 * p - 6 * j - 2 - 1 = 6 * (N - j) := by omega
  have hs_eq : 3 * p - 6 * j - 2 = 6 * (N - j) + 1 := by omega
  rw [Polynomial.derivative_mul, Polynomial.derivative_X_pow, Polynomial.derivative_pow,
    Polynomial.derivative_sub, Polynomial.derivative_one, Polynomial.derivative_X_pow]
  rw [hs_sub, hs_eq, Nat.add_sub_cancel, show (3 : ℕ) - 1 = 2 by rfl]
  have hpow1 : (1 - (X : Polynomial ℤ) ^ 3) ^ (3 * j + 1) = (1 - X ^ 3) ^ (3 * j) * (1 - X ^ 3) :=
    pow_succ _ _
  have hpow2 : (X : Polynomial ℤ) ^ (6 * (N - j) + 1) = X ^ (6 * (N - j)) * X := pow_succ _ _
  have hdiff : C ((6 * (N - j) + 1 : ℕ) : ℤ) - C (3 * p : ℤ) =
      -(2 : Polynomial ℤ) * C ((3 * j + 1 : ℕ) : ℤ) := by
    rw [← map_sub]
    have hz : ((6 * (N - j) + 1 : ℕ) : ℤ) - (3 * p : ℤ) = -2 * ((3 * j + 1 : ℕ) : ℤ) := by
      have : 6 * (N - j) + 1 + 2 * (3 * j + 1) = 3 * p := by omega
      omega
    rw [hz, map_mul, map_neg, map_ofNat]
  have hC3 : C ((3 : ℕ) : ℤ) = (3 : Polynomial ℤ) := by simp [map_ofNat]
  rw [hC3, zero_sub]
  calc
    X * (C ((6 * (N - j) + 1 : ℕ) : ℤ) * X ^ (6 * (N - j)) * (1 - X ^ 3) ^ (3 * j + 1) +
        X ^ (6 * (N - j) + 1) * (C ((3 * j + 1 : ℕ) : ℤ) * (1 - X ^ 3) ^ (3 * j) * -(3 * X ^ 2))) -
      C (3 * p : ℤ) * (X ^ (6 * (N - j) + 1) * (1 - X ^ 3) ^ (3 * j + 1))
        = (C ((6 * (N - j) + 1 : ℕ) : ℤ) - C (3 * p : ℤ)) *
            (X ^ (6 * (N - j) + 1) * (1 - X ^ 3) ^ (3 * j + 1)) -
          3 * C ((3 * j + 1 : ℕ) : ℤ) *
            (X ^ (6 * (N - j) + 1) * (1 - X ^ 3) ^ (3 * j) * X ^ 3) := by
              rw [hpow2]; ring
    _ = (-(2 : Polynomial ℤ) * C ((3 * j + 1 : ℕ) : ℤ)) *
          (X ^ (6 * (N - j) + 1) * ((1 - X ^ 3) ^ (3 * j) * (1 - X ^ 3))) -
        3 * C ((3 * j + 1 : ℕ) : ℤ) *
          (X ^ (6 * (N - j) + 1) * (1 - X ^ 3) ^ (3 * j) * X ^ 3) := by
            rw [hdiff, hpow1]
    _ = C ((3 * j + 1 : ℕ) : ℤ) *
          (X ^ (6 * (N - j) + 1) * (1 - X ^ 3) ^ (3 * j) * (-(2 : Polynomial ℤ) - X ^ 3)) := by
            ring

private lemma coeff_RHS_int {p : ℕ} (hp_odd : Odd p) (hmod : p % 3 = 2) (hp5 : 5 ≤ p) :
    ((X : Polynomial ℤ) * (1 - 4 * X ^ 3) ^ ((p - 1) / 2) * (-(2 : Polynomial ℤ) - X ^ 3) ^ p).coeff (2 * p) =
      -∑ k ∈ Finset.range ((p - 1) / 2 + 1),
        (((p - 1) / 2).choose k : ℤ) * (-4 : ℤ) ^ k * (p.choose ((p + 1) / 3 + k) : ℤ) *
          (2 : ℤ) ^ ((p + 1) / 3 + k) := by
  set N := (p - 1) / 2
  set m := (p + 1) / 3
  have h2N : 2 * N + 1 = p := by rcases hp_odd with ⟨r, rfl⟩; omega
  have h3m : 3 * m = p + 1 := by omega
  have h2p1 : 2 * p = (2 * p - 1) + 1 := by omega
  rw [mul_assoc, h2p1, Polynomial.coeff_X_mul]
  -- Expand (1 - 4 * X ^ 3) ^ N and (-2 - X ^ 3) ^ p
  have h1 : (1 - (4 : Polynomial ℤ) * X ^ 3) ^ N =
      ∑ k ∈ Finset.range (N + 1), C ((N.choose k : ℤ) * (-4 : ℤ) ^ k) * X ^ (3 * k) := by
    rw [sub_eq_add_neg, add_comm, add_pow]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [one_pow, mul_one]
    have hneg4 : -((4 : Polynomial ℤ) * X ^ 3) = C (-4 : ℤ) * X ^ 3 := by
      simp [map_neg, map_ofNat]
    rw [hneg4, mul_pow, ← map_pow, ← pow_mul, ← Polynomial.C_eq_natCast, map_mul]
    ring
  have h2 : (-(2 : Polynomial ℤ) - X ^ 3) ^ p =
      ∑ j ∈ Finset.range (p + 1),
        C ((p.choose j : ℤ) * (-1 : ℤ) ^ p * (2 : ℤ) ^ (p - j)) * X ^ (3 * j) := by
    have hfactor : (-(2 : Polynomial ℤ) - X ^ 3) = (-1 : Polynomial ℤ) * (X ^ 3 + 2) := by ring
    rw [hfactor, mul_pow, add_pow, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hneg1 : (-1 : Polynomial ℤ) ^ p = C ((-1 : ℤ) ^ p) := by simp [map_pow, map_neg, map_one]
    have h2C : (2 : Polynomial ℤ) = C (2 : ℤ) := by simp [map_ofNat]
    rw [hneg1, h2C, ← pow_mul, ← map_pow, ← Polynomial.C_eq_natCast, map_mul, map_mul]
    ring
  rw [h1, h2, Finset.sum_mul, Polynomial.finsetSum_coeff, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [Finset.mem_range] at hk
  rw [Finset.mul_sum, Polynomial.finsetSum_coeff]
  set j0 := 2 * m - 1 - k
  have hj0_mem : j0 ∈ Finset.range (p + 1) := Finset.mem_range.mpr (by omega)
  have hj0_eq : 3 * k + 3 * j0 = 2 * p - 1 := by omega
  have hp_sub_j0 : p - j0 = m + k := by omega
  rw [Finset.sum_eq_single j0]
  · have hmul : (C ((N.choose k : ℤ) * (-4 : ℤ) ^ k) * X ^ (3 * k)) *
        (C ((p.choose j0 : ℤ) * (-1 : ℤ) ^ p * (2 : ℤ) ^ (p - j0)) * X ^ (3 * j0)) =
        C (((N.choose k : ℤ) * (-4 : ℤ) ^ k) * ((p.choose j0 : ℤ) * (-1 : ℤ) ^ p * (2 : ℤ) ^ (p - j0))) *
          X ^ (2 * p - 1) := by
      calc (C ((N.choose k : ℤ) * (-4 : ℤ) ^ k) * X ^ (3 * k)) *
            (C ((p.choose j0 : ℤ) * (-1 : ℤ) ^ p * (2 : ℤ) ^ (p - j0)) * X ^ (3 * j0))
          = (C ((N.choose k : ℤ) * (-4 : ℤ) ^ k) * C ((p.choose j0 : ℤ) * (-1 : ℤ) ^ p * (2 : ℤ) ^ (p - j0))) *
              (X ^ (3 * k) * X ^ (3 * j0)) := by ring
        _ = C (((N.choose k : ℤ) * (-4 : ℤ) ^ k) * ((p.choose j0 : ℤ) * (-1 : ℤ) ^ p * (2 : ℤ) ^ (p - j0))) *
              X ^ (3 * k + 3 * j0) := by rw [← map_mul, ← pow_add]
        _ = C (((N.choose k : ℤ) * (-4 : ℤ) ^ k) * ((p.choose j0 : ℤ) * (-1 : ℤ) ^ p * (2 : ℤ) ^ (p - j0))) *
              X ^ (2 * p - 1) := by rw [hj0_eq]
    rw [hmul, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow_self, mul_one, hp_sub_j0, hp_odd.neg_one_pow]
    have hsym : p.choose j0 = p.choose (m + k) := by
      rw [← hp_sub_j0]
      exact (Nat.choose_symm (by omega : j0 ≤ p)).symm
    rw [hsym]
    ring
  · intro j hj hne
    rw [Finset.mem_range] at hj
    have hmul : (C ((N.choose k : ℤ) * (-4 : ℤ) ^ k) * X ^ (3 * k)) *
        (C ((p.choose j : ℤ) * (-1 : ℤ) ^ p * (2 : ℤ) ^ (p - j)) * X ^ (3 * j)) =
        C (((N.choose k : ℤ) * (-4 : ℤ) ^ k) * ((p.choose j : ℤ) * (-1 : ℤ) ^ p * (2 : ℤ) ^ (p - j))) *
          X ^ (3 * k + 3 * j) := by
      calc (C ((N.choose k : ℤ) * (-4 : ℤ) ^ k) * X ^ (3 * k)) *
            (C ((p.choose j : ℤ) * (-1 : ℤ) ^ p * (2 : ℤ) ^ (p - j)) * X ^ (3 * j))
          = (C ((N.choose k : ℤ) * (-4 : ℤ) ^ k) * C ((p.choose j : ℤ) * (-1 : ℤ) ^ p * (2 : ℤ) ^ (p - j))) *
              (X ^ (3 * k) * X ^ (3 * j)) := by ring
        _ = C (((N.choose k : ℤ) * (-4 : ℤ) ^ k) * ((p.choose j : ℤ) * (-1 : ℤ) ^ p * (2 : ℤ) ^ (p - j))) *
              X ^ (3 * k + 3 * j) := by rw [← map_mul, ← pow_add]
    rw [hmul, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, if_neg (by omega), mul_zero]
  · intro hnot; exact absurd hj0_mem hnot


private noncomputable def HpPoly (p : ℕ) [Fact p.Prime] : Polynomial (ZMod p) :=
  let N := (p - 1) / 2
  ∑ j ∈ Finset.range (N + 1),
    C ((N.choose j : ZMod p) * (4 : ZMod p) ^ j * (-27 : ZMod p) ^ (N - j) *
      ((3 * j + 1 : ℕ) : ZMod p)⁻¹) *
      ((X : Polynomial (ZMod p)) ^ (3 * p - 6 * j - 2) * (1 - X ^ 3) ^ (3 * j + 1))

private lemma three_j_add_one_ne0 {p : ℕ} [Fact p.Prime] (hmod : p % 3 = 2) {j : ℕ}
    (hj : j ≤ (p - 1) / 2) : ((3 * j + 1 : ℕ) : ZMod p) ≠ 0 := by
  intro h0
  have hd : p ∣ (3 * j + 1) := (ZMod.natCast_eq_zero_iff _ p).mp h0
  have hlt2p : 3 * j + 1 < 2 * p := by omega
  obtain ⟨c, hc⟩ := hd
  have hc_lt : c < 2 := by nlinarith
  have : c = 0 ∨ c = 1 := by omega
  rcases this with rfl | rfl <;> omega

private lemma three_mul_IN_eq_Hp_coeff {p : ℕ} [Fact p.Prime] (hmod : p % 3 = 2) (hp5 : 5 ≤ p) :
    (3 : ZMod p) *
      (∑ k ∈ Finset.range ((p - 1) / 2 + 1),
        (((p - 1) / 2).choose k : ZMod p) * (-4 : ZMod p) ^ k * ((3 * k + 1 : ℕ) : ZMod p)⁻¹) =
      (HpPoly p).coeff (2 * p) := by
  have hp : p.Prime := Fact.out
  have hp_odd : Odd p := hp.odd_of_ne_two (by omega)
  set N := (p - 1) / 2
  have h2N : 2 * N + 1 = p := by rcases hp_odd with ⟨r, rfl⟩; omega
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
  set IN := ∑ k ∈ Finset.range (N + 1),
      (N.choose k : ZMod p) * (-4 : ZMod p) ^ k * ((3 * k + 1 : ℕ) : ZMod p)⁻¹
  have hPhi_14 : Phi ((1 - (4 : Polynomial (ZMod p)) * X ^ 3) ^ N) = IN := by
    rw [sub_eq_add_neg, add_comm, add_pow, Phi_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [one_pow, mul_one]
    have hrew : (-((4 : Polynomial (ZMod p)) * X ^ 3)) ^ k * (N.choose k : Polynomial (ZMod p)) =
        C ((N.choose k : ZMod p) * (-4 : ZMod p) ^ k) * X ^ (3 * k) := by
      have hneg4 : (-(4 : Polynomial (ZMod p)) * X ^ 3) = C (-4 : ZMod p) * X ^ 3 := by
        simp [map_neg, map_ofNat]
      rw [show -((4 : Polynomial (ZMod p)) * X ^ 3) = -(4 : Polynomial (ZMod p)) * X ^ 3 by ring,
        hneg4, mul_pow, ← map_pow, ← pow_mul, ← Polynomial.C_eq_natCast, map_mul]
      ring
    rw [hrew, Phi_C_mul, Phi_X_pow]
  have hPhi_RHS : Phi (C (-2 : ZMod p) * (1 - 4 * X ^ 3) ^ N +
      C (-1 : ZMod p) * (X ^ (3 * p) * (1 - 4 * X ^ 3) ^ N)) = -3 * IN := by
    rw [Phi_add, Phi_C_mul, Phi_C_mul, Phi_X_pow_mul_p 3, hPhi_14]; ring
  have hPhi_LHS : Phi (((4 : Polynomial (ZMod p)) * (1 - X ^ 3) ^ 3 - 27 * X ^ 6) ^ N *
      (-(2 : Polynomial (ZMod p)) - X ^ 3)) = -((HpPoly p).coeff (2 * p)) := by
    unfold HpPoly
    dsimp only
    rw [sub_eq_add_neg, add_pow, Finset.sum_mul, Phi_sum, Polynomial.finsetSum_coeff,
      ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hj_le : j ≤ N := by rw [Finset.mem_range] at hj; omega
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
    have hderiv := deriv_Gj_zmod (p := p) (j := j) hp_odd hj_le
    have hpull : (X : Polynomial (ZMod p)) ^ (6 * (N - j)) * (1 - X ^ 3) ^ (3 * j) *
        (-(2 : Polynomial (ZMod p)) - X ^ 3) =
        C (((3 * j + 1 : ℕ) : ZMod p)⁻¹) *
          Polynomial.derivative ((X : Polynomial (ZMod p)) ^ (3 * p - 6 * j - 2) *
            (1 - X ^ 3) ^ (3 * j + 1)) := by
      rw [hderiv, ← mul_assoc, ← map_mul, inv_mul_cancel₀ (three_j_add_one_ne0 hmod hj_le),
        map_one, one_mul]
    rw [hpull, Phi_C_mul, Phi_deriv_Gj_mod2 hmod hp5 hj_le, Polynomial.coeff_C_mul]
    ring
  have hneg : (-3 : ZMod p) * IN = -((HpPoly p).coeff (2 * p)) := by
    rw [← hPhi_RHS, ← hpoly_id, hPhi_LHS]
  calc (3 : ZMod p) * IN = -((-3 : ZMod p) * IN) := by ring
    _ = -(-((HpPoly p).coeff (2 * p))) := congrArg Neg.neg hneg
    _ = (HpPoly p).coeff (2 * p) := neg_neg _

private lemma Hp_coeff_eq_S8 {p : ℕ} [Fact p.Prime] (hmod : p % 3 = 2) (hp5 : 5 ≤ p) :
    (HpPoly p).coeff (2 * p) =
      -((2 : ZMod p) ^ ((p + 1) / 3)) *
        (∑ k ∈ Finset.range ((p - 1) / 2 + 1),
          (((p - 1) / 2).choose k : ZMod p) * (8 : ZMod p) ^ k *
            ((k + (p + 1) / 3 : ℕ) : ZMod p)⁻¹) := by
  have hp : p.Prime := Fact.out
  have hp_odd : Odd p := hp.odd_of_ne_two (by omega)
  set N := (p - 1) / 2
  set m := (p + 1) / 3
  have h2N : 2 * N + 1 = p := by rcases hp_odd with ⟨r, rfl⟩; omega
  have h3m : 3 * m = p + 1 := by omega
  have hm_even : Even m := by rcases hp_odd with ⟨r, hr⟩; exact ⟨(p + 1) / 6, by omega⟩
  set M : ℕ := ∏ j ∈ Finset.range (N + 1), (3 * j + 1)
  have hM_ne0 : (M : ZMod p) ≠ 0 := by
    dsimp only [M]
    push_cast
    rw [Finset.prod_ne_zero_iff]
    intro j hj
    have hj_le : j ≤ N := by rw [Finset.mem_range] at hj; omega
    simpa [Nat.cast_add, Nat.cast_mul] using three_j_add_one_ne0 hmod hj_le
  have hdvd_M : ∀ j ∈ Finset.range (N + 1), (3 * j + 1) ∣ M :=
    fun j hj => Finset.dvd_prod_of_mem _ hj
  set HZ : Polynomial ℤ := ∑ j ∈ Finset.range (N + 1),
      C ((N.choose j : ℤ) * (4 : ℤ) ^ j * (-27 : ℤ) ^ (N - j) * ((M / (3 * j + 1) : ℕ) : ℤ)) *
        ((X : Polynomial ℤ) ^ (3 * p - 6 * j - 2) * (1 - X ^ 3) ^ (3 * j + 1))
  have hODE : (X : Polynomial ℤ) * Polynomial.derivative HZ - C (3 * p : ℤ) * HZ =
      C (M : ℤ) * ((X : Polynomial ℤ) * (1 - 4 * X ^ 3) ^ N * (-(2 : Polynomial ℤ) - X ^ 3) ^ p) := by
    have hbaseZ : (4 : Polynomial ℤ) * (1 - X ^ 3) ^ 3 - 27 * X ^ 6 =
        (1 - 4 * X ^ 3) * (-(2 : Polynomial ℤ) - X ^ 3) ^ 2 := by ring
    have hRHS_eq : (X : Polynomial ℤ) * (1 - 4 * X ^ 3) ^ N * (-(2 : Polynomial ℤ) - X ^ 3) ^ p =
        ((4 : Polynomial ℤ) * (1 - X ^ 3) ^ 3 - 27 * X ^ 6) ^ N *
          (X * (-(2 : Polynomial ℤ) - X ^ 3)) := by
      calc
        (X : Polynomial ℤ) * (1 - 4 * X ^ 3) ^ N * (-(2 : Polynomial ℤ) - X ^ 3) ^ p
            = (X : Polynomial ℤ) * (1 - 4 * X ^ 3) ^ N * (-(2 : Polynomial ℤ) - X ^ 3) ^ (2 * N + 1) := by
              rw [h2N]
        _ = ((1 - 4 * X ^ 3) * (-(2 : Polynomial ℤ) - X ^ 3) ^ 2) ^ N *
              (X * (-(2 : Polynomial ℤ) - X ^ 3)) := by
              rw [mul_pow, ← pow_mul, pow_succ]; ring
        _ = ((4 : Polynomial ℤ) * (1 - X ^ 3) ^ 3 - 27 * X ^ 6) ^ N *
              (X * (-(2 : Polynomial ℤ) - X ^ 3)) := by rw [← hbaseZ]
    rw [hRHS_eq]
    have hLHS_sum : (X : Polynomial ℤ) * Polynomial.derivative HZ - C (3 * p : ℤ) * HZ =
        ∑ j ∈ Finset.range (N + 1),
          C ((N.choose j : ℤ) * (4 : ℤ) ^ j * (-27 : ℤ) ^ (N - j) * (M : ℤ)) *
            (X ^ (6 * (N - j) + 1) * (1 - X ^ 3) ^ (3 * j) * (-(2 : Polynomial ℤ) - X ^ 3)) := by
      dsimp only [HZ]
      rw [map_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hj_le : j ≤ N := by rw [Finset.mem_range] at hj; omega
      rw [Polynomial.derivative_C_mul]
      have hMj : ((M / (3 * j + 1) : ℕ) : ℤ) * ((3 * j + 1 : ℕ) : ℤ) = (M : ℤ) := by
        exact_mod_cast Nat.div_mul_cancel (hdvd_M j hj)
      calc
        X * (C ((N.choose j : ℤ) * 4 ^ j * (-27 : ℤ) ^ (N - j) * ((M / (3 * j + 1) : ℕ) : ℤ)) *
            Polynomial.derivative (X ^ (3 * p - 6 * j - 2) * (1 - X ^ 3) ^ (3 * j + 1))) -
          C (3 * p : ℤ) * (C ((N.choose j : ℤ) * 4 ^ j * (-27 : ℤ) ^ (N - j) * ((M / (3 * j + 1) : ℕ) : ℤ)) *
            (X ^ (3 * p - 6 * j - 2) * (1 - X ^ 3) ^ (3 * j + 1)))
            = C ((N.choose j : ℤ) * 4 ^ j * (-27 : ℤ) ^ (N - j) * ((M / (3 * j + 1) : ℕ) : ℤ)) *
                (X * Polynomial.derivative (X ^ (3 * p - 6 * j - 2) * (1 - X ^ 3) ^ (3 * j + 1)) -
                 C (3 * p : ℤ) * (X ^ (3 * p - 6 * j - 2) * (1 - X ^ 3) ^ (3 * j + 1))) := by ring
        _ = C ((N.choose j : ℤ) * 4 ^ j * (-27 : ℤ) ^ (N - j) * ((M / (3 * j + 1) : ℕ) : ℤ)) *
              (C ((3 * j + 1 : ℕ) : ℤ) *
                (X ^ (6 * (N - j) + 1) * (1 - X ^ 3) ^ (3 * j) * (-(2 : Polynomial ℤ) - X ^ 3))) := by
              rw [deriv_Gj_int hp_odd hj_le]
        _ = C ((N.choose j : ℤ) * 4 ^ j * (-27 : ℤ) ^ (N - j) * (M : ℤ)) *
              (X ^ (6 * (N - j) + 1) * (1 - X ^ 3) ^ (3 * j) * (-(2 : Polynomial ℤ) - X ^ 3)) := by
              have hc_eq : ((N.choose j : ℤ) * 4 ^ j * (-27 : ℤ) ^ (N - j) * ((M / (3 * j + 1) : ℕ) : ℤ)) *
                  ((3 * j + 1 : ℕ) : ℤ) = (N.choose j : ℤ) * 4 ^ j * (-27 : ℤ) ^ (N - j) * (M : ℤ) := by
                rw [mul_assoc, hMj]
              rw [← mul_assoc, ← map_mul, hc_eq]
    rw [hLHS_sum]
    have hexp_N : ((4 : Polynomial ℤ) * (1 - X ^ 3) ^ 3 - 27 * X ^ 6) ^ N =
        ∑ j ∈ Finset.range (N + 1),
          ((4 : Polynomial ℤ) * (1 - X ^ 3) ^ 3) ^ j * (-(27 * X ^ 6)) ^ (N - j) *
            (N.choose j : Polynomial ℤ) := by
      rw [sub_eq_add_neg ((4 : Polynomial ℤ) * (1 - X ^ 3) ^ 3), add_pow]
    rw [hexp_N, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have h4C : (4 : Polynomial ℤ) = C (4 : ℤ) := by simp [map_ofNat]
    have h27C : -(27 * (X : Polynomial ℤ) ^ 6) = C (-27 : ℤ) * X ^ 6 := by simp [map_neg, map_ofNat]
    have hXsplit : (X : Polynomial ℤ) ^ (6 * (N - j) + 1) = X ^ (6 * (N - j)) * X := pow_succ _ _
    rw [h4C, h27C, hXsplit, mul_pow, mul_pow, ← pow_mul, ← pow_mul, ← map_pow, ← map_pow,
      ← Polynomial.C_eq_natCast, map_mul, map_mul, map_mul]
    ring
  have hcoeff_ode := congrArg (fun P : Polynomial ℤ => P.coeff (2 * p)) hODE
  have hLHS_coeff : ((X : Polynomial ℤ) * Polynomial.derivative HZ - C (3 * p : ℤ) * HZ).coeff (2 * p) =
      -(p : ℤ) * HZ.coeff (2 * p) := by
    rw [Polynomial.coeff_sub, Polynomial.coeff_C_mul]
    have hX : ((X : Polynomial ℤ) * Polynomial.derivative HZ).coeff (2 * p) =
        HZ.coeff (2 * p) * (2 * (p : ℤ)) := by
      have h2p1 : 2 * p = (2 * p - 1) + 1 := by omega
      have hcast : ((2 * p - 1 : ℕ) : ℤ) + 1 = 2 * (p : ℤ) := by omega
      calc ((X : Polynomial ℤ) * Polynomial.derivative HZ).coeff (2 * p)
          = ((X : Polynomial ℤ) * Polynomial.derivative HZ).coeff ((2 * p - 1) + 1) := by rw [← h2p1]
        _ = (Polynomial.derivative HZ).coeff (2 * p - 1) := Polynomial.coeff_X_mul _ _
        _ = HZ.coeff ((2 * p - 1) + 1) * (((2 * p - 1 : ℕ) : ℤ) + 1) := Polynomial.coeff_derivative _ _
        _ = HZ.coeff (2 * p) * (2 * (p : ℤ)) := by rw [← h2p1, hcast]
    rw [hX]
    ring
  rw [hLHS_coeff, Polynomial.coeff_C_mul, coeff_RHS_int hp_odd hmod hp5] at hcoeff_ode
  have hHZ_coeff : HZ.coeff (2 * p) = (M : ℤ) *
      ∑ k ∈ Finset.range (N + 1),
        (N.choose k : ℤ) * (-4 : ℤ) ^ k * ((p.choose (m + k) / p : ℕ) : ℤ) * (2 : ℤ) ^ (m + k) := by
    have hneg_mul : (-(p : ℤ)) * HZ.coeff (2 * p) = (-(p : ℤ)) * ((M : ℤ) *
        ∑ k ∈ Finset.range (N + 1),
          (N.choose k : ℤ) * (-4 : ℤ) ^ k * ((p.choose (m + k) / p : ℕ) : ℤ) * (2 : ℤ) ^ (m + k)) := by
      rw [hcoeff_ode]
      have hfactor : ∑ k ∈ Finset.range (N + 1),
          (N.choose k : ℤ) * (-4 : ℤ) ^ k * (p.choose (m + k) : ℤ) * (2 : ℤ) ^ (m + k) =
          (p : ℤ) * ∑ k ∈ Finset.range (N + 1),
            (N.choose k : ℤ) * (-4 : ℤ) ^ k * ((p.choose (m + k) / p : ℕ) : ℤ) * (2 : ℤ) ^ (m + k) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k hk => ?_
        rw [Finset.mem_range] at hk
        have hdvd : p ∣ p.choose (m + k) := hp.dvd_choose_self (by omega) (by omega)
        have hch : (p.choose (m + k) : ℤ) = (p : ℤ) * ((p.choose (m + k) / p : ℕ) : ℤ) := by
          exact_mod_cast (Nat.mul_div_cancel' hdvd).symm
        rw [hch]; ring
      rw [hfactor]; ring
    exact mul_left_cancel₀ (by omega : (-(p : ℤ)) ≠ 0) hneg_mul
  have hHZ_mod : (HZ.coeff (2 * p) : ZMod p) = (M : ZMod p) * (HpPoly p).coeff (2 * p) := by
    unfold HpPoly
    dsimp only [HZ]
    rw [Polynomial.finsetSum_coeff, Polynomial.finsetSum_coeff, Int.cast_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hj_le : j ≤ N := by rw [Finset.mem_range] at hj; omega
    rw [Polynomial.coeff_C_mul, Polynomial.coeff_C_mul]
    have hmap_poly : (((X : Polynomial ℤ) ^ (3 * p - 6 * j - 2) * (1 - X ^ 3) ^ (3 * j + 1)).coeff (2 * p) : ZMod p) =
        ((X : Polynomial (ZMod p)) ^ (3 * p - 6 * j - 2) * (1 - X ^ 3) ^ (3 * j + 1)).coeff (2 * p) := by
      have hm := Polynomial.coeff_map (Int.castRingHom (ZMod p)) (2 * p)
        (p := (X : Polynomial ℤ) ^ (3 * p - 6 * j - 2) * (1 - X ^ 3) ^ (3 * j + 1))
      simpa using hm.symm
    have hMj_z : ((M / (3 * j + 1) : ℕ) : ZMod p) =
        (M : ZMod p) * ((3 * j + 1 : ℕ) : ZMod p)⁻¹ := by
      have hnat : ((M / (3 * j + 1) : ℕ) : ZMod p) * ((3 * j + 1 : ℕ) : ZMod p) = (M : ZMod p) := by
        have h := congrArg (fun x : ℕ => (x : ZMod p)) (Nat.div_mul_cancel (hdvd_M j hj))
        simpa [Nat.cast_mul] using h
      calc ((M / (3 * j + 1) : ℕ) : ZMod p)
          = ((M / (3 * j + 1) : ℕ) : ZMod p) * (((3 * j + 1 : ℕ) : ZMod p) * ((3 * j + 1 : ℕ) : ZMod p)⁻¹) := by
            rw [mul_inv_cancel₀ (three_j_add_one_ne0 hmod hj_le), mul_one]
        _ = (((M / (3 * j + 1) : ℕ) : ZMod p) * ((3 * j + 1 : ℕ) : ZMod p)) * ((3 * j + 1 : ℕ) : ZMod p)⁻¹ := by ring
        _ = (M : ZMod p) * ((3 * j + 1 : ℕ) : ZMod p)⁻¹ := by rw [hnat]
    rw [Int.cast_mul, hmap_poly]
    simp only [Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_ofNat, Int.cast_natCast]
    rw [hMj_z]
    ring
  have hcast_HZ := congrArg (fun x : ℤ => (x : ZMod p)) hHZ_coeff
  rw [hHZ_mod, Int.cast_mul, Int.cast_natCast, Int.cast_sum] at hcast_HZ
  have hHp_eq : (HpPoly p).coeff (2 * p) =
      ∑ k ∈ Finset.range (N + 1),
        (((N.choose k : ℤ) * (-4 : ℤ) ^ k * ((p.choose (m + k) / p : ℕ) : ℤ) * (2 : ℤ) ^ (m + k) : ℤ) : ZMod p) :=
    mul_left_cancel₀ hM_ne0 hcast_HZ
  rw [hHp_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [Finset.mem_range] at hk
  simp only [Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_ofNat, Int.cast_natCast]
  rw [choose_p_div_p_zmod (by omega : 1 ≤ m + k) (by omega : m + k < p)]
  have hsign : (-1 : ZMod p) ^ (m + k - 1) = -((-1 : ZMod p) ^ k) := by
    obtain ⟨t, ht⟩ := hm_even
    have hsplit : m + k - 1 = (2 * t - 1) + k := by omega
    rw [hsplit, pow_add]
    have hodd : Odd (2 * t - 1) := ⟨t - 1, by omega⟩
    rw [hodd.neg_one_pow]; ring
  rw [hsign, pow_add, show (-4 : ZMod p) ^ k = (-1 : ZMod p) ^ k * (4 : ZMod p) ^ k by
    rw [← mul_pow]; ring]
  have h8 : (4 : ZMod p) ^ k * (2 : ZMod p) ^ k = (8 : ZMod p) ^ k := by rw [← mul_pow]; norm_num
  have hneg_sq : (-1 : ZMod p) ^ k * (-1 : ZMod p) ^ k = 1 := by rw [← mul_pow]; norm_num
  have hcomm : ((m + k : ℕ) : ZMod p) = ((k + m : ℕ) : ZMod p) := by rw [add_comm]
  rw [hcomm]
  calc
    (N.choose k : ZMod p) * ((-1 : ZMod p) ^ k * (4 : ZMod p) ^ k) *
        (-((-1 : ZMod p) ^ k) * ((k + m : ℕ) : ZMod p)⁻¹) *
        ((2 : ZMod p) ^ m * (2 : ZMod p) ^ k)
        = -(2 : ZMod p) ^ m * ((N.choose k : ZMod p) *
            (((-1 : ZMod p) ^ k * (-1 : ZMod p) ^ k) * ((4 : ZMod p) ^ k * (2 : ZMod p) ^ k)) *
            ((k + m : ℕ) : ZMod p)⁻¹) := by ring
    _ = -(2 : ZMod p) ^ m * ((N.choose k : ZMod p) * (8 : ZMod p) ^ k *
          ((k + m : ℕ) : ZMod p)⁻¹) := by rw [hneg_sq, h8, one_mul]

private lemma three_mul_IN_eq_S8 {p : ℕ} [Fact p.Prime] (hmod : p % 3 = 2) (hp5 : 5 ≤ p) :
    (3 : ZMod p) *
      (∑ k ∈ Finset.range ((p - 1) / 2 + 1),
        (((p - 1) / 2).choose k : ZMod p) * (-4 : ZMod p) ^ k * ((3 * k + 1 : ℕ) : ZMod p)⁻¹) =
      -((2 : ZMod p) ^ ((p + 1) / 3)) *
        (∑ k ∈ Finset.range ((p - 1) / 2 + 1),
          (((p - 1) / 2).choose k : ZMod p) * (8 : ZMod p) ^ k *
            ((k + (p + 1) / 3 : ℕ) : ZMod p)⁻¹) :=
  (three_mul_IN_eq_Hp_coeff hmod hp5).trans (Hp_coeff_eq_S8 hmod hp5)

/-! ### Part 4: Pure `Polynomial (ZMod p)` Antiderivative Chain -/

private lemma eq_of_deriv_eq_of_deg_lt_p {p : ℕ} [Fact p.Prime] {F G : Polynomial (ZMod p)}
    (hF : F.natDegree < p) (hG : G.natDegree < p)
    (hderiv : Polynomial.derivative F = Polynomial.derivative G)
    (heval0 : F.eval 0 = G.eval 0) : F = G := by
  have hp : p.Prime := Fact.out
  ext n
  cases n with
  | zero =>
    rw [Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_zero_eq_eval_zero, heval0]
  | succ d =>
    by_cases hlt : d + 1 < p
    · have hcoeff := congrArg (fun P : Polynomial (ZMod p) => P.coeff d) hderiv
      rw [Polynomial.coeff_derivative, Polynomial.coeff_derivative] at hcoeff
      have hd_ne0 : ((d : ZMod p) + 1) ≠ 0 := by
        have hcast : ((d : ZMod p) + 1) = ((d + 1 : ℕ) : ZMod p) := by push_cast; rfl
        rw [hcast]
        intro h0
        have hd : p ∣ (d + 1) := (ZMod.natCast_eq_zero_iff _ p).mp h0
        have := Nat.le_of_dvd (by omega) hd
        omega
      exact mul_right_cancel₀ hd_ne0 hcoeff
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : F.natDegree < d + 1),
        Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : G.natDegree < d + 1)]

private lemma eq_sub_C_X_pow_of_deriv_eq_of_deg_le_p {p : ℕ} [Fact p.Prime] {R B : Polynomial (ZMod p)}
    (hR : R.natDegree ≤ p) (hB : B.natDegree < p)
    (hderiv : Polynomial.derivative R = Polynomial.derivative B)
    (hR0 : R.eval 0 = 0) (hB0 : B.eval 0 = 0) (hR1 : R.eval 1 = 0) :
    R = B - C (B.eval 1) * X ^ p := by
  have hp : p.Prime := Fact.out
  have hdiff : R - B = C (R.coeff p) * X ^ p := by
    ext n
    rw [Polynomial.coeff_sub, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    by_cases hnp : n = p
    · subst hnp
      rw [if_pos rfl, mul_one, Polynomial.coeff_eq_zero_of_natDegree_lt hB, sub_zero]
    · rw [if_neg hnp, mul_zero, sub_eq_zero]
      cases n with
      | zero =>
        rw [Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_zero_eq_eval_zero, hR0, hB0]
      | succ d =>
        by_cases hlt : d + 1 < p
        · have hcoeff := congrArg (fun P : Polynomial (ZMod p) => P.coeff d) hderiv
          rw [Polynomial.coeff_derivative, Polynomial.coeff_derivative] at hcoeff
          have hd_ne0 : ((d : ZMod p) + 1) ≠ 0 := by
            have hcast : ((d : ZMod p) + 1) = ((d + 1 : ℕ) : ZMod p) := by push_cast; rfl
            rw [hcast]
            intro h0
            have hd : p ∣ (d + 1) := (ZMod.natCast_eq_zero_iff _ p).mp h0
            have := Nat.le_of_dvd (by omega) hd
            omega
          exact mul_right_cancel₀ hd_ne0 hcoeff
        · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : R.natDegree < d + 1),
            Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : B.natDegree < d + 1)]
  have hev := congrArg (fun P : Polynomial (ZMod p) => P.eval 1) hdiff
  simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
    Polynomial.eval_X, one_pow, mul_one, hR1, zero_sub] at hev
  rw [← hev] at hdiff
  calc R = B + (R - B) := by ring
    _ = B + C (-(B.eval 1)) * X ^ p := by rw [hdiff]
    _ = B - C (B.eval 1) * X ^ p := by rw [map_neg]; ring

private lemma zmod_two_pow_p {p : ℕ} [Fact p.Prime] : (2 : ZMod p) ^ p = 2 := by
  have h2 : (2 : ZMod p) = 1 + 1 := by norm_num
  rw [h2, add_pow_char, one_pow]

private lemma zmod_three_pow_p {p : ℕ} [Fact p.Prime] : (3 : ZMod p) ^ p = 3 := by
  have h3 : (3 : ZMod p) = 2 + 1 := by norm_num
  rw [h3, add_pow_char, zmod_two_pow_p, one_pow]

private lemma poly_sum_natDegree_le {R : Type*} [Semiring R] {ι : Type*} (s : Finset ι)
    (f : ι → Polynomial R) (d : ℕ) (h : ∀ i ∈ s, (f i).natDegree ≤ d) :
    (∑ i ∈ s, f i).natDegree ≤ d := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    have h1 := Polynomial.natDegree_add_le (f a) (∑ i ∈ s, f i)
    have ha_le := h a (Finset.mem_insert_self a s)
    have hs_le := ih (fun i hi => h i (Finset.mem_insert_of_mem hi))
    omega

private lemma beta_sum_zmod {p : ℕ} [Fact p.Prime] :
    ∀ (r a : ℕ), a + r + 1 < p →
      ∑ j ∈ Finset.range (r + 1),
        (r.choose j : ZMod p) * (-1 : ZMod p) ^ (r - j) * ((a + j + 1 : ℕ) : ZMod p)⁻¹ =
        (-1 : ZMod p) ^ r * (r.factorial : ZMod p) * (a.factorial : ZMod p) *
          (((a + r + 1).factorial : ℕ) : ZMod p)⁻¹ := by
  have hp : p.Prime := Fact.out
  intro r
  induction r with
  | zero =>
    intro a ha
    rw [Nat.zero_add, Finset.range_one, Finset.sum_singleton]
    simp only [Nat.choose_self, Nat.sub_zero, pow_zero, Nat.add_zero, Nat.cast_one, one_mul,
      Nat.factorial_zero]
    rw [Nat.factorial_succ, Nat.cast_mul, mul_inv]
    have ha_ne0 : (a.factorial : ZMod p) ≠ 0 := by
      intro h0
      have hd := (ZMod.natCast_eq_zero_iff _ p).mp h0
      have := hp.dvd_factorial.mp hd
      omega
    calc ((a + 1 : ℕ) : ZMod p)⁻¹
        = (a.factorial : ZMod p) * (a.factorial : ZMod p)⁻¹ * ((a + 1 : ℕ) : ZMod p)⁻¹ := by
          rw [mul_inv_cancel₀ ha_ne0, one_mul]
      _ = (a.factorial : ZMod p) * (((a + 1 : ℕ) : ZMod p)⁻¹ * (a.factorial : ZMod p)⁻¹) := by ring
  | succ r ih =>
    intro a ha
    -- Split using Pascal's identity on Finset.range (r + 2)
    have hsplit : ∑ j ∈ Finset.range (r + 2),
        ((r + 1).choose j : ZMod p) * (-1 : ZMod p) ^ (r + 1 - j) * ((a + j + 1 : ℕ) : ZMod p)⁻¹ =
        -(∑ j ∈ Finset.range (r + 1),
            (r.choose j : ZMod p) * (-1 : ZMod p) ^ (r - j) * ((a + j + 1 : ℕ) : ZMod p)⁻¹) +
        (∑ j ∈ Finset.range (r + 1),
            (r.choose j : ZMod p) * (-1 : ZMod p) ^ (r - j) * ((a + 1 + j + 1 : ℕ) : ZMod p)⁻¹) := by
      rw [Finset.sum_range_succ']
      simp only [Nat.choose_zero_right, Nat.sub_zero, Nat.add_zero, Nat.cast_one, one_mul]
      have hrest : ∑ j ∈ Finset.range (r + 1),
          ((r + 1).choose (j + 1) : ZMod p) * (-1 : ZMod p) ^ (r + 1 - (j + 1)) *
            ((a + (j + 1) + 1 : ℕ) : ZMod p)⁻¹ =
          (∑ j ∈ Finset.range (r + 1),
            (r.choose j : ZMod p) * (-1 : ZMod p) ^ (r - j) * ((a + 1 + j + 1 : ℕ) : ZMod p)⁻¹) +
          (∑ j ∈ Finset.range (r + 1),
            (r.choose (j + 1) : ZMod p) * (-1 : ZMod p) ^ (r - j) * ((a + (j + 1) + 1 : ℕ) : ZMod p)⁻¹) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Nat.choose_succ_succ, show r + 1 - (j + 1) = r - j by omega,
          show a + (j + 1) + 1 = a + 1 + j + 1 by omega]
        push_cast; ring
      rw [hrest]
      -- Combine the first sum with the j = 0 term
      have hneg_first : -(∑ j ∈ Finset.range (r + 1),
            (r.choose j : ZMod p) * (-1 : ZMod p) ^ (r - j) * ((a + j + 1 : ℕ) : ZMod p)⁻¹) =
          (-1 : ZMod p) ^ (r + 1) * ((a + 1 : ℕ) : ZMod p)⁻¹ +
          ∑ j ∈ Finset.range (r + 1),
            (r.choose (j + 1) : ZMod p) * (-1 : ZMod p) ^ (r - j) * ((a + (j + 1) + 1 : ℕ) : ZMod p)⁻¹ := by
        have htop : (r.choose (r + 1) : ZMod p) * (-1 : ZMod p) ^ (r - r) *
            ((a + (r + 1) + 1 : ℕ) : ZMod p)⁻¹ = 0 := by
          rw [Nat.choose_eq_zero_of_lt (by omega)]; simp
        have hshift : ∑ j ∈ Finset.range (r + 1),
            (r.choose (j + 1) : ZMod p) * (-1 : ZMod p) ^ (r - j) * ((a + (j + 1) + 1 : ℕ) : ZMod p)⁻¹ =
            ∑ j ∈ Finset.range r,
              (r.choose (j + 1) : ZMod p) * (-1 : ZMod p) ^ (r - j) * ((a + (j + 1) + 1 : ℕ) : ZMod p)⁻¹ := by
          rw [Finset.sum_range_succ, htop, add_zero]
        rw [hshift, Finset.sum_range_succ', neg_add, ← Finset.sum_neg_distrib]
        simp only [Nat.choose_zero_right, Nat.sub_zero, Nat.add_zero, Nat.cast_one, one_mul]
        have h0 : -((-1 : ZMod p) ^ r * ((a + 1 : ℕ) : ZMod p)⁻¹) =
            (-1 : ZMod p) ^ (r + 1) * ((a + 1 : ℕ) : ZMod p)⁻¹ := by rw [pow_succ]; ring
        rw [h0, add_comm]
        congr 1
        refine Finset.sum_congr rfl fun j hj => ?_
        rw [Finset.mem_range] at hj
        have hexp : r - j = (r - (j + 1)) + 1 := by omega
        rw [hexp, pow_succ]; ring
      rw [hneg_first]; ring
    rw [hsplit, ih a (by omega), ih (a + 1) (by omega)]
    have hfac1 : ((a + (r + 1) + 1).factorial : ZMod p) =
        ((a + r + 2 : ℕ) : ZMod p) * ((a + r + 1).factorial : ZMod p) := by
      have : a + (r + 1) + 1 = (a + r + 1) + 1 := by omega
      rw [this, Nat.factorial_succ]; push_cast; ring
    have hfac2 : ((a + 1 + r + 1).factorial : ZMod p) = ((a + (r + 1) + 1).factorial : ZMod p) := by
      rw [show a + 1 + r + 1 = a + (r + 1) + 1 by omega]
    have har2_ne0 : ((a + r + 2 : ℕ) : ZMod p) ≠ 0 := by
      intro h0
      have hd := (ZMod.natCast_eq_zero_iff _ p).mp h0
      have := Nat.le_of_dvd (by omega) hd
      omega
    have hinv_rel : (((a + r + 1).factorial : ℕ) : ZMod p)⁻¹ =
        ((a + r + 2 : ℕ) : ZMod p) * (((a + (r + 1) + 1).factorial : ℕ) : ZMod p)⁻¹ := by
      rw [hfac1, mul_inv, ← mul_assoc, mul_inv_cancel₀ har2_ne0, one_mul]
    rw [hfac2, hinv_rel, Nat.factorial_succ a, Nat.factorial_succ r, pow_succ]
    push_cast
    ring


private lemma zmod_ne0_of_lt {p t : ℕ} [Fact p.Prime] (ht1 : 1 ≤ t) (htp : t < p) :
    (t : ZMod p) ≠ 0 := by
  intro h0
  have hd := (ZMod.natCast_eq_zero_iff t p).mp h0
  have := Nat.le_of_dvd (by omega) hd
  omega

private noncomputable def BPoly (p m : ℕ) [Fact p.Prime] : Polynomial (ZMod p) :=
  ∑ j ∈ Finset.range m,
    C (((m - 1).choose j : ZMod p) * (-1 : ZMod p) ^ j * ((m + j : ℕ) : ZMod p)⁻¹) * X ^ (m + j)

private noncomputable def PPoly (p m : ℕ) [Fact p.Prime] : Polynomial (ZMod p) :=
  ∑ j ∈ Finset.range m,
    C (((m - 1).choose j : ZMod p) * ((m + j : ℕ) : ZMod p)⁻¹) * X ^ (m + j)

private noncomputable def RPoly (p m : ℕ) [Fact p.Prime] : Polynomial (ZMod p) :=
  ∑ j ∈ Finset.range m,
    C (((m - 1).choose j : ZMod p) * ((m + j : ℕ) : ZMod p)⁻¹) *
      (X ^ (m + j) * (1 - X) ^ (p - (m + j)))

private noncomputable def QPoly (p m : ℕ) [Fact p.Prime] : Polynomial (ZMod p) :=
  ∑ j ∈ Finset.range m,
    C (((m - 1).choose j : ZMod p) * (-1 : ZMod p) ^ (m - 1 - j) * ((2 * j + 1 : ℕ) : ZMod p)⁻¹) *
      X ^ (2 * j + 1)

private noncomputable def SPoly (p N m : ℕ) [Fact p.Prime] : Polynomial (ZMod p) :=
  ∑ j ∈ Finset.range m,
    C (((m - 1).choose j : ZMod p) * (-1 : ZMod p) ^ (m - 1 - j) * ((N + j + 1 : ℕ) : ZMod p)⁻¹) *
      X ^ (N + j + 1)

private noncomputable def TPoly (p N m : ℕ) [Fact p.Prime] : Polynomial (ZMod p) :=
  ∑ k ∈ Finset.range (N + 1),
    C ((N.choose k : ZMod p) * (8 : ZMod p) ^ k * ((k + m : ℕ) : ZMod p)⁻¹) * X ^ (k + m)

private lemma natDegree_linear_le {p : ℕ} [Fact p.Prime] (a b : ZMod p) :
    (C a + C b * (X : Polynomial (ZMod p))).natDegree ≤ 1 := by
  have ha := Polynomial.natDegree_add_le (C a) (C b * (X : Polynomial (ZMod p)))
  have hm := Polynomial.natDegree_C_mul_le b (X : Polynomial (ZMod p))
  have hx := Polynomial.natDegree_X_le (R := ZMod p)
  rw [Polynomial.natDegree_C] at ha
  omega

private lemma BPoly_deg_deriv {p : ℕ} [Fact p.Prime] (hmod : p % 3 = 2) (hp5 : 5 ≤ p) :
    (BPoly p ((p + 1) / 3)).natDegree < p ∧ (BPoly p ((p + 1) / 3)).eval 0 = 0 ∧
      Polynomial.derivative (BPoly p ((p + 1) / 3)) = X ^ ((p + 1) / 3 - 1) * (1 - X) ^ ((p + 1) / 3 - 1) := by
  set m := (p + 1) / 3
  refine ⟨?_, ?_, ?_⟩
  · have hle : (BPoly p m).natDegree ≤ 2 * m - 1 := by
      unfold BPoly
      refine poly_sum_natDegree_le _ _ _ fun j hj => ?_
      rw [Finset.mem_range] at hj
      have h1 := Polynomial.natDegree_C_mul_le
        (((m - 1).choose j : ZMod p) * (-1 : ZMod p) ^ j * ((m + j : ℕ) : ZMod p)⁻¹)
        ((X : Polynomial (ZMod p)) ^ (m + j))
      have h2 := Polynomial.natDegree_X_pow_le (R := ZMod p) (m + j)
      omega
    omega
  · unfold BPoly
    rw [Polynomial.eval_finsetSum]
    exact Finset.sum_eq_zero fun j _ => by simp [zero_pow (by omega : m + j ≠ 0)]
  · unfold BPoly
    rw [map_sum]
    have hterm : ∀ j ∈ Finset.range m,
        Polynomial.derivative (C (((m - 1).choose j : ZMod p) * (-1 : ZMod p) ^ j *
          ((m + j : ℕ) : ZMod p)⁻¹) * X ^ (m + j)) =
        X ^ (m - 1) * ((-X) ^ j * (1 : Polynomial (ZMod p)) ^ (m - 1 - j) *
          ((m - 1).choose j : Polynomial (ZMod p))) := by
      intro j hj
      rw [Finset.mem_range] at hj
      rw [Polynomial.derivative_C_mul, Polynomial.derivative_X_pow, ← mul_assoc, ← map_mul]
      have hinv : ((m - 1).choose j : ZMod p) * (-1 : ZMod p) ^ j * ((m + j : ℕ) : ZMod p)⁻¹ *
          ((m + j : ℕ) : ZMod p) = ((m - 1).choose j : ZMod p) * (-1 : ZMod p) ^ j := by
        rw [mul_assoc, inv_mul_cancel₀ (zmod_ne0_of_lt (by omega) (by omega)), mul_one]
      rw [hinv, one_pow, mul_one, neg_pow (X : Polynomial (ZMod p)), ← Polynomial.C_eq_natCast]
      have hneg1 : (-1 : Polynomial (ZMod p)) ^ j = C ((-1 : ZMod p) ^ j) := by
        simp [map_pow, map_neg, map_one]
      rw [hneg1, map_mul, show m + j - 1 = (m - 1) + j by omega, pow_add]
      ring
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
    rw [show Finset.range m = Finset.range ((m - 1) + 1) by congr 1; omega, ← add_pow, add_comm, ← sub_eq_add_neg]

private lemma PPoly_deg_deriv {p : ℕ} [Fact p.Prime] (hmod : p % 3 = 2) (hp5 : 5 ≤ p) :
    (PPoly p ((p + 1) / 3)).natDegree < p ∧ (PPoly p ((p + 1) / 3)).eval 0 = 0 ∧
      Polynomial.derivative (PPoly p ((p + 1) / 3)) = X ^ ((p + 1) / 3 - 1) * (1 + X) ^ ((p + 1) / 3 - 1) := by
  set m := (p + 1) / 3
  refine ⟨?_, ?_, ?_⟩
  · have hle : (PPoly p m).natDegree ≤ 2 * m - 1 := by
      unfold PPoly
      refine poly_sum_natDegree_le _ _ _ fun j hj => ?_
      rw [Finset.mem_range] at hj
      have h1 := Polynomial.natDegree_C_mul_le
        (((m - 1).choose j : ZMod p) * ((m + j : ℕ) : ZMod p)⁻¹)
        ((X : Polynomial (ZMod p)) ^ (m + j))
      have h2 := Polynomial.natDegree_X_pow_le (R := ZMod p) (m + j)
      omega
    omega
  · unfold PPoly
    rw [Polynomial.eval_finsetSum]
    exact Finset.sum_eq_zero fun j _ => by simp [zero_pow (by omega : m + j ≠ 0)]
  · unfold PPoly
    rw [map_sum]
    have hterm : ∀ j ∈ Finset.range m,
        Polynomial.derivative (C (((m - 1).choose j : ZMod p) *
          ((m + j : ℕ) : ZMod p)⁻¹) * X ^ (m + j)) =
        X ^ (m - 1) * (X ^ j * (1 : Polynomial (ZMod p)) ^ (m - 1 - j) *
          ((m - 1).choose j : Polynomial (ZMod p))) := by
      intro j hj
      rw [Finset.mem_range] at hj
      rw [Polynomial.derivative_C_mul, Polynomial.derivative_X_pow, ← mul_assoc, ← map_mul]
      have hinv : ((m - 1).choose j : ZMod p) * ((m + j : ℕ) : ZMod p)⁻¹ *
          ((m + j : ℕ) : ZMod p) = ((m - 1).choose j : ZMod p) := by
        rw [mul_assoc, inv_mul_cancel₀ (zmod_ne0_of_lt (by omega) (by omega)), mul_one]
      rw [hinv, one_pow, mul_one, ← Polynomial.C_eq_natCast,
        show m + j - 1 = (m - 1) + j by omega, pow_add]
      ring
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
    rw [show Finset.range m = Finset.range ((m - 1) + 1) by congr 1; omega, ← add_pow, add_comm]

private lemma RPoly_props {p : ℕ} [Fact p.Prime] (hmod : p % 3 = 2) (hp5 : 5 ≤ p) :
    (RPoly p ((p + 1) / 3)).natDegree ≤ p ∧ (RPoly p ((p + 1) / 3)).eval 0 = 0 ∧ (RPoly p ((p + 1) / 3)).eval 1 = 0 ∧
      Polynomial.derivative (RPoly p ((p + 1) / 3)) = X ^ ((p + 1) / 3 - 1) * (1 - X) ^ ((p + 1) / 3 - 1) := by
  set m := (p + 1) / 3
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold RPoly
    refine poly_sum_natDegree_le _ _ _ fun j hj => ?_
    rw [Finset.mem_range] at hj
    have h1 := Polynomial.natDegree_C_mul_le
      (((m - 1).choose j : ZMod p) * ((m + j : ℕ) : ZMod p)⁻¹)
      ((X : Polynomial (ZMod p)) ^ (m + j) * (1 - X) ^ (p - (m + j)))
    have h2 := Polynomial.natDegree_mul_le
      (p := (X : Polynomial (ZMod p)) ^ (m + j)) (q := (1 - X) ^ (p - (m + j)))
    have h3 := Polynomial.natDegree_X_pow_le (R := ZMod p) (m + j)
    have h4 := Polynomial.natDegree_pow_le (p := (1 - (X : Polynomial (ZMod p)))) (n := p - (m + j))
    have h1x : (1 - (X : Polynomial (ZMod p))).natDegree ≤ 1 := by
      have : (1 - (X : Polynomial (ZMod p))) = C (1 : ZMod p) + C (-1 : ZMod p) * X := by
        simp [map_neg, map_one]; ring
      rw [this]; exact natDegree_linear_le 1 (-1)
    have h5 : ((1 - (X : Polynomial (ZMod p))) ^ (p - (m + j))).natDegree ≤ p - (m + j) :=
      calc ((1 - (X : Polynomial (ZMod p))) ^ (p - (m + j))).natDegree
          ≤ (p - (m + j)) * (1 - (X : Polynomial (ZMod p))).natDegree := h4
        _ ≤ (p - (m + j)) * 1 := Nat.mul_le_mul_left _ h1x
        _ = p - (m + j) := mul_one _
    omega
  · unfold RPoly
    rw [Polynomial.eval_finsetSum]
    exact Finset.sum_eq_zero fun j _ => by simp [zero_pow (by omega : m + j ≠ 0)]
  · unfold RPoly
    rw [Polynomial.eval_finsetSum]
    exact Finset.sum_eq_zero fun j hj => by
      rw [Finset.mem_range] at hj
      simp [zero_pow (by omega : p - (m + j) ≠ 0)]
  · unfold RPoly
    rw [map_sum]
    have hterm : ∀ j ∈ Finset.range m,
        Polynomial.derivative (C (((m - 1).choose j : ZMod p) * ((m + j : ℕ) : ZMod p)⁻¹) *
          (X ^ (m + j) * (1 - X) ^ (p - (m + j)))) =
        X ^ (m - 1) * (1 - X) ^ (m - 1) *
          (X ^ j * (1 - X) ^ (m - 1 - j) * ((m - 1).choose j : Polynomial (ZMod p))) := by
      intro j hj
      rw [Finset.mem_range] at hj
      rw [Polynomial.derivative_C_mul, Polynomial.derivative_mul, Polynomial.derivative_X_pow,
        Polynomial.derivative_pow, Polynomial.derivative_sub, Polynomial.derivative_one,
        Polynomial.derivative_X]
      have hp_sub_cast : ((p - (m + j) : ℕ) : ZMod p) = -((m + j : ℕ) : ZMod p) := by
        rw [Nat.cast_sub (by omega : m + j ≤ p), ZMod.natCast_self, zero_sub]
      rw [hp_sub_cast, map_neg, zero_sub]
      have hpowA : (X : Polynomial (ZMod p)) ^ (m + j) = X ^ (m + j - 1) * X := by
        have h := pow_succ (X : Polynomial (ZMod p)) (m + j - 1)
        rwa [show m + j - 1 + 1 = m + j by omega] at h
      have hpowB : (1 - (X : Polynomial (ZMod p))) ^ (p - (m + j)) =
          (1 - X) ^ (p - (m + j) - 1) * (1 - X) := by
        have h := pow_succ (1 - (X : Polynomial (ZMod p))) (p - (m + j) - 1)
        rwa [show p - (m + j) - 1 + 1 = p - (m + j) by omega] at h
      have hinner : C ((m + j : ℕ) : ZMod p) * X ^ (m + j - 1) * (1 - X) ^ (p - (m + j)) +
          X ^ (m + j) * (-C ((m + j : ℕ) : ZMod p) * (1 - X) ^ (p - (m + j) - 1) * -1) =
          C ((m + j : ℕ) : ZMod p) * (X ^ (m + j - 1) * (1 - X) ^ (p - (m + j) - 1)) := by
        rw [hpowA, hpowB]; ring
      rw [hinner, ← mul_assoc, ← map_mul]
      have hinv : ((m - 1).choose j : ZMod p) * ((m + j : ℕ) : ZMod p)⁻¹ *
          ((m + j : ℕ) : ZMod p) = ((m - 1).choose j : ZMod p) := by
        rw [mul_assoc, inv_mul_cancel₀ (zmod_ne0_of_lt (by omega) (by omega)), mul_one]
      rw [hinv, ← Polynomial.C_eq_natCast,
        show m + j - 1 = (m - 1) + j by omega,
        show p - (m + j) - 1 = (m - 1) + (m - 1 - j) by omega,
        pow_add, pow_add]
      ring
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
    rw [show Finset.range m = Finset.range ((m - 1) + 1) by congr 1; omega, ← add_pow]
    have hsum1 : (X : Polynomial (ZMod p)) + (1 - X) = 1 := by ring
    rw [hsum1, one_pow, mul_one]

private lemma PPoly_eval_one_eq_zero {p : ℕ} [Fact p.Prime] (hmod : p % 3 = 2) (hp5 : 5 ≤ p) :
    (PPoly p ((p + 1) / 3)).eval 1 = 0 := by
  have hp : p.Prime := Fact.out
  have h2ne : (2 : ZMod p) ≠ 0 := by simpa using zmod_ne0_of_lt (p := p) (t := 2) (by omega) (by omega)
  have ⟨hB_deg, hB0, hB_deriv⟩ := BPoly_deg_deriv (p := p) hmod hp5
  have ⟨hR_deg, hR0, hR1, hR_deriv⟩ := RPoly_props (p := p) hmod hp5
  have hB_sym : BPoly p ((p + 1) / 3) + (BPoly p ((p + 1) / 3)).comp (1 - X) = C ((BPoly p ((p + 1) / 3)).eval 1) := by
    apply eq_of_deriv_eq_of_deg_lt_p
    · have h1 := Polynomial.natDegree_add_le (BPoly p ((p + 1) / 3)) ((BPoly p ((p + 1) / 3)).comp (1 - X))
      have h2 := Polynomial.natDegree_comp_le (p := BPoly p ((p + 1) / 3)) (q := 1 - X)
      have h1x : (1 - (X : Polynomial (ZMod p))).natDegree ≤ 1 := by
        have : (1 - (X : Polynomial (ZMod p))) = C (1 : ZMod p) + C (-1 : ZMod p) * X := by
          simp [map_neg, map_one]; ring
        rw [this]; exact natDegree_linear_le 1 (-1)
      have h3 : ((BPoly p ((p + 1) / 3)).comp (1 - X)).natDegree ≤ (BPoly p ((p + 1) / 3)).natDegree :=
        calc ((BPoly p ((p + 1) / 3)).comp (1 - X)).natDegree
            ≤ (BPoly p ((p + 1) / 3)).natDegree * (1 - (X : Polynomial (ZMod p))).natDegree := h2
          _ ≤ (BPoly p ((p + 1) / 3)).natDegree * 1 := Nat.mul_le_mul_left _ h1x
          _ = (BPoly p ((p + 1) / 3)).natDegree := mul_one _
      omega
    · rw [Polynomial.natDegree_C]; exact hp.pos
    · rw [Polynomial.derivative_add, Polynomial.derivative_comp, hB_deriv,
        Polynomial.derivative_sub, Polynomial.derivative_one, Polynomial.derivative_X,
        Polynomial.derivative_C]
      simp only [Polynomial.mul_comp, Polynomial.pow_comp, Polynomial.sub_comp,
        Polynomial.one_comp, Polynomial.X_comp]
      ring
    · simp [Polynomial.eval_comp, hB0]
  have h1sub : (1 : ZMod p) - 2⁻¹ = 2⁻¹ := by
    apply mul_left_cancel₀ h2ne
    rw [mul_sub, mul_one, mul_inv_cancel₀ h2ne]; ring
  have hB_half : (2 : ZMod p) * (BPoly p ((p + 1) / 3)).eval (2⁻¹ : ZMod p) = (BPoly p ((p + 1) / 3)).eval 1 := by
    have hev := congrArg (fun P : Polynomial (ZMod p) => P.eval (2⁻¹ : ZMod p)) hB_sym
    simp only [Polynomial.eval_add, Polynomial.eval_comp, Polynomial.eval_sub,
      Polynomial.eval_one, Polynomial.eval_X, Polynomial.eval_C, h1sub] at hev
    calc (2 : ZMod p) * (BPoly p ((p + 1) / 3)).eval 2⁻¹ = (BPoly p ((p + 1) / 3)).eval 2⁻¹ + (BPoly p ((p + 1) / 3)).eval 2⁻¹ := by ring
      _ = (BPoly p ((p + 1) / 3)).eval 1 := hev
  have hR_eq : RPoly p ((p + 1) / 3) = BPoly p ((p + 1) / 3) - C ((BPoly p ((p + 1) / 3)).eval 1) * X ^ p :=
    eq_sub_C_X_pow_of_deriv_eq_of_deg_le_p hR_deg hB_deg (by rw [hR_deriv, hB_deriv]) hR0 hB0 hR1
  have hev := congrArg (fun P : Polynomial (ZMod p) => P.eval (2⁻¹ : ZMod p)) hR_eq
  have h2inv_p : (2⁻¹ : ZMod p) ^ p = 2⁻¹ := by rw [inv_pow, zmod_two_pow_p]
  have hRHS0 : (BPoly p ((p + 1) / 3) - C ((BPoly p ((p + 1) / 3)).eval 1) * X ^ p).eval (2⁻¹ : ZMod p) = 0 := by
    simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X, h2inv_p]
    apply mul_left_cancel₀ h2ne
    rw [mul_zero, mul_sub, hB_half]
    calc (BPoly p ((p + 1) / 3)).eval 1 - 2 * ((BPoly p ((p + 1) / 3)).eval 1 * 2⁻¹)
        = (BPoly p ((p + 1) / 3)).eval 1 - (BPoly p ((p + 1) / 3)).eval 1 * (2 * 2⁻¹) := by ring
      _ = (BPoly p ((p + 1) / 3)).eval 1 - (BPoly p ((p + 1) / 3)).eval 1 * 1 := by rw [mul_inv_cancel₀ h2ne]
      _ = 0 := by ring
  have hLHS_eq : (RPoly p ((p + 1) / 3)).eval (2⁻¹ : ZMod p) = (2⁻¹ : ZMod p) * (PPoly p ((p + 1) / 3)).eval 1 := by
    unfold RPoly PPoly
    rw [Polynomial.eval_finsetSum, Polynomial.eval_finsetSum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [Finset.mem_range] at hj
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
      Polynomial.eval_X, Polynomial.eval_sub, Polynomial.eval_one, one_pow, mul_one, h1sub]
    rw [← pow_add, show (p + 1) / 3 + j + (p - ((p + 1) / 3 + j)) = p by omega, h2inv_p]
    ring
  rw [hLHS_eq, hRHS0] at hev
  exact (mul_eq_zero.mp hev).resolve_left (inv_ne_zero h2ne)

private lemma QPoly_eval_three_eq_one {p : ℕ} [Fact p.Prime] (hmod : p % 3 = 2) (hp5 : 5 ≤ p) :
    (QPoly p ((p + 1) / 3)).eval 3 = (QPoly p ((p + 1) / 3)).eval 1 := by
  set m := (p + 1) / 3
  have ⟨hP_deg, hP0, hP_deriv⟩ := PPoly_deg_deriv (p := p) hmod hp5
  have hP1 := PPoly_eval_one_eq_zero (p := p) hmod hp5
  have hQ_deg : (QPoly p ((p + 1) / 3)).natDegree < p := by
    change (QPoly p m).natDegree < p
    have hle : (QPoly p m).natDegree ≤ 2 * m - 1 := by
      unfold QPoly
      refine poly_sum_natDegree_le _ _ _ fun j hj => ?_
      rw [Finset.mem_range] at hj
      have h1 := Polynomial.natDegree_C_mul_le
        (((m - 1).choose j : ZMod p) * (-1 : ZMod p) ^ (m - 1 - j) * ((2 * j + 1 : ℕ) : ZMod p)⁻¹)
        ((X : Polynomial (ZMod p)) ^ (2 * j + 1))
      have h2 := Polynomial.natDegree_X_pow_le (R := ZMod p) (2 * j + 1)
      omega
    omega
  have hQ_deriv : Polynomial.derivative (QPoly p ((p + 1) / 3)) = (X ^ 2 - 1) ^ (m - 1) := by
    change Polynomial.derivative (QPoly p m) = (X ^ 2 - 1) ^ (m - 1)
    unfold QPoly
    rw [map_sum]
    have hterm : ∀ j ∈ Finset.range m,
        Polynomial.derivative (C (((m - 1).choose j : ZMod p) * (-1 : ZMod p) ^ (m - 1 - j) *
          ((2 * j + 1 : ℕ) : ZMod p)⁻¹) * X ^ (2 * j + 1)) =
        (X ^ 2) ^ j * (-1 : Polynomial (ZMod p)) ^ (m - 1 - j) *
          ((m - 1).choose j : Polynomial (ZMod p)) := by
      intro j hj
      rw [Finset.mem_range] at hj
      rw [Polynomial.derivative_C_mul, Polynomial.derivative_X_pow, ← mul_assoc, ← map_mul]
      have hinv : ((m - 1).choose j : ZMod p) * (-1 : ZMod p) ^ (m - 1 - j) *
          ((2 * j + 1 : ℕ) : ZMod p)⁻¹ * ((2 * j + 1 : ℕ) : ZMod p) =
          ((m - 1).choose j : ZMod p) * (-1 : ZMod p) ^ (m - 1 - j) := by
        rw [mul_assoc, inv_mul_cancel₀ (zmod_ne0_of_lt (by omega) (by omega)), mul_one]
      rw [hinv, Nat.add_sub_cancel, ← pow_mul, ← Polynomial.C_eq_natCast]
      have hneg1 : (-1 : Polynomial (ZMod p)) ^ (m - 1 - j) = C ((-1 : ZMod p) ^ (m - 1 - j)) := by
        simp [map_pow, map_neg, map_one]
      rw [hneg1, map_mul]; ring
    rw [Finset.sum_congr rfl hterm, show Finset.range m = Finset.range ((m - 1) + 1) by congr 1; omega, ← add_pow, ← sub_eq_add_neg]
  have hQ_comp : (QPoly p ((p + 1) / 3)).comp (1 + 2 * X) - C ((QPoly p ((p + 1) / 3)).eval 1) =
      C (2 * (4 : ZMod p) ^ (m - 1)) * PPoly p ((p + 1) / 3) := by
    apply eq_of_deriv_eq_of_deg_lt_p
    · have h1 := Polynomial.natDegree_sub_le ((QPoly p ((p + 1) / 3)).comp (1 + 2 * X)) (C ((QPoly p ((p + 1) / 3)).eval 1))
      have h2 := Polynomial.natDegree_comp_le (p := QPoly p ((p + 1) / 3)) (q := 1 + 2 * X)
      have h12x : (1 + (2 : Polynomial (ZMod p)) * X).natDegree ≤ 1 := by
        have : (1 + (2 : Polynomial (ZMod p)) * X) = C (1 : ZMod p) + C (2 : ZMod p) * X := by
          simp [map_one, map_ofNat]
        rw [this]; exact natDegree_linear_le 1 2
      have h3 : ((QPoly p ((p + 1) / 3)).comp (1 + 2 * X)).natDegree ≤ (QPoly p ((p + 1) / 3)).natDegree :=
        calc ((QPoly p ((p + 1) / 3)).comp (1 + 2 * X)).natDegree
            ≤ (QPoly p ((p + 1) / 3)).natDegree * (1 + (2 : Polynomial (ZMod p)) * X).natDegree := h2
          _ ≤ (QPoly p ((p + 1) / 3)).natDegree * 1 := Nat.mul_le_mul_left _ h12x
          _ = (QPoly p ((p + 1) / 3)).natDegree := mul_one _
      rw [Polynomial.natDegree_C] at h1
      omega
    · have := Polynomial.natDegree_C_mul_le (2 * (4 : ZMod p) ^ (m - 1)) (PPoly p ((p + 1) / 3)); omega
    · rw [Polynomial.derivative_sub, Polynomial.derivative_comp, hQ_deriv, Polynomial.derivative_C,
        sub_zero, Polynomial.derivative_C_mul, hP_deriv,
        Polynomial.derivative_add, Polynomial.derivative_one, zero_add]
      have hd2x : Polynomial.derivative ((2 : Polynomial (ZMod p)) * X) = 2 := by
        have h2C : (2 : Polynomial (ZMod p)) = C (2 : ZMod p) := by simp [map_ofNat]
        rw [h2C, Polynomial.derivative_C_mul, Polynomial.derivative_X, mul_one]
      rw [hd2x]
      simp only [Polynomial.pow_comp, Polynomial.sub_comp, Polynomial.one_comp, Polynomial.X_comp]
      have hsq : (1 + (2 : Polynomial (ZMod p)) * X) ^ 2 - 1 = 4 * (X * (1 + X)) := by ring
      rw [hsq, mul_pow, mul_pow]
      have h4C : (4 : Polynomial (ZMod p)) ^ (m - 1) = C ((4 : ZMod p) ^ (m - 1)) := by
        simp [map_pow, map_ofNat]
      have h2C : (2 : Polynomial (ZMod p)) = C (2 : ZMod p) := by simp [map_ofNat]
      rw [h4C, h2C, map_mul]; ring
    · simp [Polynomial.eval_comp, hP0]
  have hev := congrArg (fun P : Polynomial (ZMod p) => P.eval 1) hQ_comp
  simp only [Polynomial.eval_sub, Polynomial.eval_comp, Polynomial.eval_add,
    Polynomial.eval_one, Polynomial.eval_mul, Polynomial.eval_ofNat, Polynomial.eval_X,
    Polynomial.eval_C, hP1, mul_zero] at hev
  rw [show (1 : ZMod p) + 2 * 1 = 3 by ring] at hev
  exact sub_eq_zero.mp hev

private lemma SPoly_deg_deriv_diff {p : ℕ} [Fact p.Prime] (hmod : p % 3 = 2) (hp5 : 5 ≤ p) :
    (SPoly p ((p - 1) / 2) ((p + 1) / 3)).natDegree < p ∧
      Polynomial.derivative (SPoly p ((p - 1) / 2) ((p + 1) / 3)) = (X - 1) ^ ((p + 1) / 3 - 1) * X ^ ((p - 1) / 2) ∧
      (SPoly p ((p - 1) / 2) ((p + 1) / 3)).eval 9 - (SPoly p ((p - 1) / 2) ((p + 1) / 3)).eval 1 = 2 * (SPoly p ((p - 1) / 2) ((p + 1) / 3)).eval 1 := by
  have hp : p.Prime := Fact.out
  have hp_odd : Odd p := hp.odd_of_ne_two (by omega)
  set N := (p - 1) / 2
  set m := (p + 1) / 3
  have h2N : 2 * N + 1 = p := by rcases hp_odd with ⟨r, rfl⟩; omega
  refine ⟨?_, ?_, ?_⟩
  · have hle : (SPoly p N m).natDegree ≤ N + m := by
      unfold SPoly
      refine poly_sum_natDegree_le _ _ _ fun j hj => ?_
      rw [Finset.mem_range] at hj
      have h1 := Polynomial.natDegree_C_mul_le
        (((m - 1).choose j : ZMod p) * (-1 : ZMod p) ^ (m - 1 - j) * ((N + j + 1 : ℕ) : ZMod p)⁻¹)
        ((X : Polynomial (ZMod p)) ^ (N + j + 1))
      have h2 := Polynomial.natDegree_X_pow_le (R := ZMod p) (N + j + 1)
      omega
    omega
  · unfold SPoly
    rw [map_sum]
    have hterm : ∀ j ∈ Finset.range m,
        Polynomial.derivative (C (((m - 1).choose j : ZMod p) * (-1 : ZMod p) ^ (m - 1 - j) *
          ((N + j + 1 : ℕ) : ZMod p)⁻¹) * X ^ (N + j + 1)) =
        (X ^ j * (-1 : Polynomial (ZMod p)) ^ (m - 1 - j) *
          ((m - 1).choose j : Polynomial (ZMod p))) * X ^ N := by
      intro j hj
      rw [Finset.mem_range] at hj
      rw [Polynomial.derivative_C_mul, Polynomial.derivative_X_pow, ← mul_assoc, ← map_mul]
      have hinv : ((m - 1).choose j : ZMod p) * (-1 : ZMod p) ^ (m - 1 - j) *
          ((N + j + 1 : ℕ) : ZMod p)⁻¹ * ((N + j + 1 : ℕ) : ZMod p) =
          ((m - 1).choose j : ZMod p) * (-1 : ZMod p) ^ (m - 1 - j) := by
        rw [mul_assoc, inv_mul_cancel₀ (zmod_ne0_of_lt (by omega) (by omega)), mul_one]
      rw [hinv, Nat.add_sub_cancel, pow_add, ← Polynomial.C_eq_natCast]
      have hneg1 : (-1 : Polynomial (ZMod p)) ^ (m - 1 - j) = C ((-1 : ZMod p) ^ (m - 1 - j)) := by
        simp [map_pow, map_neg, map_one]
      rw [hneg1, map_mul]; ring
    rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul, show Finset.range m = Finset.range ((m - 1) + 1) by congr 1; omega,
      ← add_pow, ← sub_eq_add_neg]
  · have hS_sq : ∀ a : ZMod p, a ^ p = a → (SPoly p ((p - 1) / 2) ((p + 1) / 3)).eval (a ^ 2) = 2 * a * (QPoly p ((p + 1) / 3)).eval a := by
      intro a hap
      change (SPoly p N m).eval (a ^ 2) = 2 * a * (QPoly p m).eval a
      unfold SPoly QPoly
      rw [Polynomial.eval_finsetSum, Polynomial.eval_finsetSum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [Finset.mem_range] at hj
      have h3m : 3 * m = p + 1 := by omega
      simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
      have h2Nj : (2 : ZMod p) * ((N + j + 1 : ℕ) : ZMod p) = ((2 * j + 1 : ℕ) : ZMod p) := by
        have hnat : 2 * (N + j + 1) = p + (2 * j + 1) := by omega
        have := congrArg (fun x : ℕ => (x : ZMod p)) hnat
        push_cast at this; simpa using this
      have hNj_ne0 : ((N + j + 1 : ℕ) : ZMod p) ≠ 0 :=
        zmod_ne0_of_lt (t := N + j + 1) (by omega) (by omega)
      have hinv_Nj : ((N + j + 1 : ℕ) : ZMod p)⁻¹ = 2 * ((2 * j + 1 : ℕ) : ZMod p)⁻¹ := by
        apply mul_left_cancel₀ hNj_ne0
        rw [mul_inv_cancel₀ hNj_ne0]
        symm
        calc ((N + j + 1 : ℕ) : ZMod p) * (2 * ((2 * j + 1 : ℕ) : ZMod p)⁻¹)
            = (2 * ((N + j + 1 : ℕ) : ZMod p)) * ((2 * j + 1 : ℕ) : ZMod p)⁻¹ := by ring
          _ = ((2 * j + 1 : ℕ) : ZMod p) * ((2 * j + 1 : ℕ) : ZMod p)⁻¹ := by rw [h2Nj]
          _ = 1 := mul_inv_cancel₀ (zmod_ne0_of_lt (by omega) (by omega))
      have ha_pow : (a ^ 2) ^ (N + j + 1) = a * a ^ (2 * j + 1) := by
        rw [← pow_mul, show 2 * (N + j + 1) = p + (2 * j + 1) by omega, pow_add, hap]
      rw [hinv_Nj, ha_pow]; ring
    have hS1 : (SPoly p ((p - 1) / 2) ((p + 1) / 3)).eval 1 = 2 * (QPoly p ((p + 1) / 3)).eval 1 := by
      have := hS_sq 1 (one_pow p); simpa using this
    have hS9 : (SPoly p ((p - 1) / 2) ((p + 1) / 3)).eval 9 = 6 * (QPoly p ((p + 1) / 3)).eval 3 := by
      have := hS_sq 3 zmod_three_pow_p
      rw [show (3 : ZMod p) ^ 2 = 9 by ring] at this
      calc (SPoly p ((p - 1) / 2) ((p + 1) / 3)).eval 9 = 2 * 3 * (QPoly p ((p + 1) / 3)).eval 3 := this
        _ = 6 * (QPoly p ((p + 1) / 3)).eval 3 := by ring
    rw [hS9, QPoly_eval_three_eq_one hmod hp5, hS1]; ring

private lemma S8_eval_zmod {p : ℕ} [Fact p.Prime] (hmod : p % 3 = 2) (hp5 : 5 ≤ p) :
    (8 : ZMod p) ^ ((p + 1) / 3) *
      (∑ k ∈ Finset.range ((p - 1) / 2 + 1),
        (((p - 1) / 2).choose k : ZMod p) * (8 : ZMod p) ^ k *
          ((k + (p + 1) / 3 : ℕ) : ZMod p)⁻¹) =
      -2 * ((((p + 1) / 3 - 1).factorial : ℕ) : ZMod p) * (((p - 1) / 2).factorial : ZMod p) *
        ((((p - 1) / 2 + (p + 1) / 3).factorial : ℕ) : ZMod p)⁻¹ := by
  have hp : p.Prime := Fact.out
  have hp_odd : Odd p := hp.odd_of_ne_two (by omega)
  set N := (p - 1) / 2
  set m := (p + 1) / 3
  have hm_even : Even m := by rcases hp_odd with ⟨r, hr⟩; exact ⟨(p + 1) / 6, by omega⟩
  have ⟨hS_deg, hS_deriv, hS9_sub_S1⟩ := SPoly_deg_deriv_diff (p := p) hmod hp5
  have hT_deg : (TPoly p ((p - 1) / 2) ((p + 1) / 3)).natDegree < p := by
    change (TPoly p N m).natDegree < p
    have hle : (TPoly p N m).natDegree ≤ N + m := by
      unfold TPoly
      refine poly_sum_natDegree_le _ _ _ fun k hk => ?_
      rw [Finset.mem_range] at hk
      have h1 := Polynomial.natDegree_C_mul_le
        ((N.choose k : ZMod p) * (8 : ZMod p) ^ k * ((k + m : ℕ) : ZMod p)⁻¹)
        ((X : Polynomial (ZMod p)) ^ (k + m))
      have h2 := Polynomial.natDegree_X_pow_le (R := ZMod p) (k + m)
      omega
    omega
  have hT0 : (TPoly p ((p - 1) / 2) ((p + 1) / 3)).eval 0 = 0 := by
    change (TPoly p N m).eval 0 = 0
    unfold TPoly
    rw [Polynomial.eval_finsetSum]
    exact Finset.sum_eq_zero fun k _ => by simp [zero_pow (by omega : k + m ≠ 0)]
  have hT_deriv : Polynomial.derivative (TPoly p ((p - 1) / 2) ((p + 1) / 3)) = X ^ (m - 1) * (1 + 8 * X) ^ N := by
    change Polynomial.derivative (TPoly p N m) = X ^ (m - 1) * (1 + 8 * X) ^ N
    unfold TPoly
    rw [map_sum]
    have hterm : ∀ k ∈ Finset.range (N + 1),
        Polynomial.derivative (C ((N.choose k : ZMod p) * (8 : ZMod p) ^ k *
          ((k + m : ℕ) : ZMod p)⁻¹) * X ^ (k + m)) =
        X ^ (m - 1) * ((8 * X) ^ k * (1 : Polynomial (ZMod p)) ^ (N - k) *
          (N.choose k : Polynomial (ZMod p))) := by
      intro k hk
      rw [Finset.mem_range] at hk
      rw [Polynomial.derivative_C_mul, Polynomial.derivative_X_pow, ← mul_assoc, ← map_mul]
      have hinv : (N.choose k : ZMod p) * (8 : ZMod p) ^ k * ((k + m : ℕ) : ZMod p)⁻¹ *
          ((k + m : ℕ) : ZMod p) = (N.choose k : ZMod p) * (8 : ZMod p) ^ k := by
        rw [mul_assoc, inv_mul_cancel₀ (zmod_ne0_of_lt (by omega) (by omega)), mul_one]
      rw [hinv, one_pow, mul_one, mul_pow, ← Polynomial.C_eq_natCast]
      have h8C : (8 : Polynomial (ZMod p)) ^ k = C ((8 : ZMod p) ^ k) := by
        simp [map_pow, map_ofNat]
      rw [h8C, map_mul, show k + m - 1 = (m - 1) + k by omega, pow_add]; ring
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, ← add_pow, add_comm]
  have hS_comp : (SPoly p ((p - 1) / 2) ((p + 1) / 3)).comp (1 + 8 * X) - C ((SPoly p ((p - 1) / 2) ((p + 1) / 3)).eval 1) =
      C ((8 : ZMod p) ^ m) * TPoly p ((p - 1) / 2) ((p + 1) / 3) := by
    apply eq_of_deriv_eq_of_deg_lt_p
    · have h1 := Polynomial.natDegree_sub_le ((SPoly p ((p - 1) / 2) ((p + 1) / 3)).comp (1 + 8 * X)) (C ((SPoly p ((p - 1) / 2) ((p + 1) / 3)).eval 1))
      have h2 := Polynomial.natDegree_comp_le (p := SPoly p ((p - 1) / 2) ((p + 1) / 3)) (q := 1 + 8 * X)
      have h18x : (1 + (8 : Polynomial (ZMod p)) * X).natDegree ≤ 1 := by
        have : (1 + (8 : Polynomial (ZMod p)) * X) = C (1 : ZMod p) + C (8 : ZMod p) * X := by
          simp [map_one, map_ofNat]
        rw [this]; exact natDegree_linear_le 1 8
      have h3 : ((SPoly p ((p - 1) / 2) ((p + 1) / 3)).comp (1 + 8 * X)).natDegree ≤ (SPoly p ((p - 1) / 2) ((p + 1) / 3)).natDegree :=
        calc ((SPoly p ((p - 1) / 2) ((p + 1) / 3)).comp (1 + 8 * X)).natDegree
            ≤ (SPoly p ((p - 1) / 2) ((p + 1) / 3)).natDegree * (1 + (8 : Polynomial (ZMod p)) * X).natDegree := h2
          _ ≤ (SPoly p ((p - 1) / 2) ((p + 1) / 3)).natDegree * 1 := Nat.mul_le_mul_left _ h18x
          _ = (SPoly p ((p - 1) / 2) ((p + 1) / 3)).natDegree := mul_one _
      rw [Polynomial.natDegree_C] at h1; omega
    · have := Polynomial.natDegree_C_mul_le ((8 : ZMod p) ^ m) (TPoly p ((p - 1) / 2) ((p + 1) / 3)); omega
    · rw [Polynomial.derivative_sub, Polynomial.derivative_comp, hS_deriv, Polynomial.derivative_C,
        sub_zero, Polynomial.derivative_C_mul, hT_deriv,
        Polynomial.derivative_add, Polynomial.derivative_one, zero_add]
      have hd8x : Polynomial.derivative ((8 : Polynomial (ZMod p)) * X) = 8 := by
        have h8C : (8 : Polynomial (ZMod p)) = C (8 : ZMod p) := by simp [map_ofNat]
        rw [h8C, Polynomial.derivative_C_mul, Polynomial.derivative_X, mul_one]
      rw [hd8x]
      simp only [Polynomial.mul_comp, Polynomial.pow_comp, Polynomial.sub_comp,
        Polynomial.one_comp, Polynomial.X_comp]
      have hsub1 : (1 + (8 : Polynomial (ZMod p)) * X) - 1 = 8 * X := by ring
      rw [hsub1, mul_pow]
      have h8m : (8 : Polynomial (ZMod p)) ^ (m - 1) * 8 = C ((8 : ZMod p) ^ m) := by
        rw [← pow_succ, show m - 1 + 1 = m by omega]; simp [map_pow, map_ofNat]
      change (8 : Polynomial (ZMod p)) *
          ((8 : Polynomial (ZMod p)) ^ (m - 1) * X ^ (m - 1) * (1 + 8 * X) ^ N) =
        C ((8 : ZMod p) ^ m) * (X ^ (m - 1) * (1 + 8 * X) ^ N)
      calc (8 : Polynomial (ZMod p)) *
            ((8 : Polynomial (ZMod p)) ^ (m - 1) * X ^ (m - 1) * (1 + 8 * X) ^ N)
          = ((8 : Polynomial (ZMod p)) ^ (m - 1) * 8) * (X ^ (m - 1) * (1 + 8 * X) ^ N) := by ring
        _ = C ((8 : ZMod p) ^ m) * (X ^ (m - 1) * (1 + 8 * X) ^ N) := by rw [h8m]
    · simp [Polynomial.eval_comp, hT0]
  have hev_T : (SPoly p ((p - 1) / 2) ((p + 1) / 3)).eval 9 - (SPoly p ((p - 1) / 2) ((p + 1) / 3)).eval 1 = (8 : ZMod p) ^ m * (TPoly p ((p - 1) / 2) ((p + 1) / 3)).eval 1 := by
    have hev := congrArg (fun P : Polynomial (ZMod p) => P.eval 1) hS_comp
    simp only [Polynomial.eval_sub, Polynomial.eval_comp, Polynomial.eval_add,
      Polynomial.eval_one, Polynomial.eval_mul, Polynomial.eval_ofNat, Polynomial.eval_X,
      Polynomial.eval_C] at hev
    rw [show (1 : ZMod p) + 8 * 1 = 9 by ring] at hev
    exact hev
  have hT1_eq : (TPoly p ((p - 1) / 2) ((p + 1) / 3)).eval 1 = ∑ k ∈ Finset.range (N + 1),
      (N.choose k : ZMod p) * (8 : ZMod p) ^ k * ((k + m : ℕ) : ZMod p)⁻¹ := by
    change (TPoly p N m).eval 1 = _
    unfold TPoly
    rw [Polynomial.eval_finsetSum]
    refine Finset.sum_congr rfl fun k _ => by simp
  have hS1_beta : (SPoly p ((p - 1) / 2) ((p + 1) / 3)).eval 1 =
      -(((m - 1).factorial : ℕ) : ZMod p) * (N.factorial : ZMod p) *
        (((N + m).factorial : ℕ) : ZMod p)⁻¹ := by
    change (SPoly p N m).eval 1 = _
    unfold SPoly
    rw [Polynomial.eval_finsetSum]
    have h1 : ∑ j ∈ Finset.range m,
        (C (((m - 1).choose j : ZMod p) * (-1 : ZMod p) ^ (m - 1 - j) * ((N + j + 1 : ℕ) : ZMod p)⁻¹) *
          X ^ (N + j + 1)).eval 1 =
        ∑ j ∈ Finset.range ((m - 1) + 1),
          ((m - 1).choose j : ZMod p) * (-1 : ZMod p) ^ ((m - 1) - j) * ((N + j + 1 : ℕ) : ZMod p)⁻¹ := by
      rw [show Finset.range ((m - 1) + 1) = Finset.range m by congr 1; omega]
      refine Finset.sum_congr rfl fun j _ => by simp
    rw [h1, beta_sum_zmod (m - 1) N (by omega)]
    have hm1_odd : Odd (m - 1) := by rcases hm_even with ⟨t, ht⟩; exact ⟨t - 1, by omega⟩
    rw [hm1_odd.neg_one_pow, show N + (m - 1) + 1 = N + m by omega]
    ring
  rw [← hT1_eq, ← hev_T, hS9_sub_S1, hS1_beta]
  ring

/-! ### Part 5: Final `ZMod p` Product Congruence & Main Theorem `OeisA208425.conjecture_3` -/

private lemma B_mul_IN_eq_two {p : ℕ} [Fact p.Prime] (hmod : p % 3 = 2) (hp5 : 5 ≤ p) :
    ((2 * ((p + 1) / 3)).choose ((p + 1) / 3) : ZMod p) *
      (∑ k ∈ Finset.range ((p - 1) / 2 + 1),
        (((p - 1) / 2).choose k : ZMod p) * (-4 : ZMod p) ^ k * ((3 * k + 1 : ℕ) : ZMod p)⁻¹) = 2 := by
  have hp : p.Prime := Fact.out
  have hp2 : p ≠ 2 := by omega
  have hp_odd : Odd p := hp.odd_of_ne_two hp2
  set N := (p - 1) / 2
  set m := (p + 1) / 3
  have h2N : 2 * N + 1 = p := by rcases hp_odd with ⟨r, rfl⟩; omega
  have h3m : 3 * m = p + 1 := by omega
  have hne0_lt : ∀ t : ℕ, 1 ≤ t → t < p → (t : ZMod p) ≠ 0 := fun t ht1 htp h0 => by
    have hd := (ZMod.natCast_eq_zero_iff t p).mp h0
    have := Nat.le_of_dvd (by omega) hd
    omega
  -- Key factorial congruence: (2m)! * N! = 4^m * m! * (N + m)! in ZMod p
  have hfac_cong : ((2 * m).factorial : ZMod p) * (N.factorial : ZMod p) =
      (4 : ZMod p) ^ m * (m.factorial : ZMod p) * ((N + m).factorial : ZMod p) := by
    have hsplit : ∀ k : ℕ, k ≤ m →
        ((2 * k).factorial : ZMod p) * (N.factorial : ZMod p) =
          (4 : ZMod p) ^ k * (k.factorial : ZMod p) * ((N + k).factorial : ZMod p) := by
      intro k
      induction k with
      | zero => intro _; simp
      | succ k ih =>
        intro hk1
        have hk : k ≤ m := by omega
        have hstep_2k : (2 * (k + 1)).factorial = (2 * k + 2) * (2 * k + 1) * (2 * k).factorial := by
          rw [show 2 * (k + 1) = (2 * k + 1) + 1 by omega, Nat.factorial_succ, Nat.factorial_succ]; ring
        have h2Nk : (2 : ZMod p) * ((N + k + 1 : ℕ) : ZMod p) = ((2 * k + 1 : ℕ) : ZMod p) := by
          have hnat : 2 * (N + k + 1) = p + (2 * k + 1) := by omega
          have := congrArg (fun x : ℕ => (x : ZMod p)) hnat
          push_cast at this
          simpa using this
        rw [hstep_2k, Nat.factorial_succ k, show N + (k + 1) = (N + k) + 1 by omega,
          Nat.factorial_succ (N + k)]
        push_cast
        calc
          ((2 * (k : ZMod p) + 2) * (2 * (k : ZMod p) + 1) * ((2 * k).factorial : ZMod p)) * (N.factorial : ZMod p)
              = (2 * (k : ZMod p) + 2) * ((2 * k + 1 : ℕ) : ZMod p) *
                  (((2 * k).factorial : ZMod p) * (N.factorial : ZMod p)) := by push_cast; ring
          _ = (2 * (k : ZMod p) + 2) * (2 * ((N + k + 1 : ℕ) : ZMod p)) *
                ((4 : ZMod p) ^ k * (k.factorial : ZMod p) * ((N + k).factorial : ZMod p)) := by
                rw [h2Nk, ih hk]
          _ = (4 : ZMod p) ^ (k + 1) * (((k : ZMod p) + 1) * (k.factorial : ZMod p)) *
                (((N : ZMod p) + (k : ZMod p) + 1) * ((N + k).factorial : ZMod p)) := by
                rw [pow_succ]; push_cast; ring
    exact hsplit m le_rfl
  -- Combine three_mul_IN_eq_S8 and S8_eval_zmod!
  set IN := ∑ k ∈ Finset.range (N + 1),
      (N.choose k : ZMod p) * (-4 : ZMod p) ^ k * ((3 * k + 1 : ℕ) : ZMod p)⁻¹
  set S8 := ∑ k ∈ Finset.range (N + 1),
      (N.choose k : ZMod p) * (8 : ZMod p) ^ k * ((k + m : ℕ) : ZMod p)⁻¹
  have h1 : (3 : ZMod p) * IN = -((2 : ZMod p) ^ m) * S8 := three_mul_IN_eq_S8 hmod hp5
  have h2 : (8 : ZMod p) ^ m * S8 =
      -2 * (((m - 1).factorial : ℕ) : ZMod p) * (N.factorial : ZMod p) *
        (((N + m).factorial : ℕ) : ZMod p)⁻¹ := S8_eval_zmod hmod hp5
  have h4m_ne0 : (4 : ZMod p) ^ m ≠ 0 := pow_ne_zero m (hne0_lt 4 (by omega) (by omega))
  have h8eq : (8 : ZMod p) ^ m = (4 : ZMod p) ^ m * (2 : ZMod p) ^ m := by
    rw [← mul_pow]; norm_num
  have h3IN_4m : (4 : ZMod p) ^ m * ((3 : ZMod p) * IN) =
      2 * (((m - 1).factorial : ℕ) : ZMod p) * (N.factorial : ZMod p) *
        (((N + m).factorial : ℕ) : ZMod p)⁻¹ := by
    calc (4 : ZMod p) ^ m * ((3 : ZMod p) * IN)
        = (4 : ZMod p) ^ m * (-((2 : ZMod p) ^ m) * S8) := by rw [h1]
      _ = -(((4 : ZMod p) ^ m * (2 : ZMod p) ^ m) * S8) := by ring
      _ = -((8 : ZMod p) ^ m * S8) := by rw [h8eq]
      _ = -(-2 * (((m - 1).factorial : ℕ) : ZMod p) * (N.factorial : ZMod p) *
            (((N + m).factorial : ℕ) : ZMod p)⁻¹) := by rw [h2]
      _ = 2 * (((m - 1).factorial : ℕ) : ZMod p) * (N.factorial : ZMod p) *
            (((N + m).factorial : ℕ) : ZMod p)⁻¹ := by ring
  -- Multiply by m!^2 * (N + m)! * (B) and simplify using (2m)! = B * m!^2 and 3 * m = 1 in ZMod p!
  have hB_fac : ((2 * m).choose m : ZMod p) * (m.factorial : ZMod p) ^ 2 = ((2 * m).factorial : ZMod p) := by
    have hnat := Nat.choose_mul_factorial_mul_factorial (show m ≤ 2 * m by omega)
    rw [show 2 * m - m = m by omega] at hnat
    have := congrArg (fun x : ℕ => (x : ZMod p)) hnat
    push_cast at this
    rw [← this]; ring
  have h3m_z : (3 : ZMod p) * (m : ZMod p) = 1 := by
    have := congrArg (fun x : ℕ => (x : ZMod p)) h3m
    push_cast at this
    simpa using this
  have hm_fac : (m.factorial : ZMod p) = (m : ZMod p) * (((m - 1).factorial : ℕ) : ZMod p) := by
    have h := Nat.factorial_succ (m - 1)
    rw [show m - 1 + 1 = m by omega] at h
    have := congrArg (fun x : ℕ => (x : ZMod p)) h
    simpa [Nat.cast_mul] using this
  have hNm_ne0 : (((N + m).factorial : ℕ) : ZMod p) ≠ 0 := by
    intro h0
    have hd := (ZMod.natCast_eq_zero_iff _ p).mp h0
    have := hp.dvd_factorial.mp hd
    omega
  have hm_fac_ne0 : (m.factorial : ZMod p) ≠ 0 := by
    intro h0
    have hd := (ZMod.natCast_eq_zero_iff _ p).mp h0
    have := hp.dvd_factorial.mp hd
    omega
  have hprod_ne0 : (4 : ZMod p) ^ m * (m.factorial : ZMod p) ^ 2 * (((N + m).factorial : ℕ) : ZMod p) ≠ 0 :=
    mul_ne_zero (mul_ne_zero h4m_ne0 (pow_ne_zero 2 hm_fac_ne0)) hNm_ne0
  apply mul_left_cancel₀ hprod_ne0
  calc
    ((4 : ZMod p) ^ m * (m.factorial : ZMod p) ^ 2 * (((N + m).factorial : ℕ) : ZMod p)) *
        (((2 * m).choose m : ZMod p) * IN)
        = (((2 * m).choose m : ZMod p) * (m.factorial : ZMod p) ^ 2) *
            (((N + m).factorial : ℕ) : ZMod p) * ((4 : ZMod p) ^ m * IN) := by ring
    _ = ((2 * m).factorial : ZMod p) * (((N + m).factorial : ℕ) : ZMod p) *
          ((4 : ZMod p) ^ m * IN) := by rw [hB_fac]
    _ = ((2 * m).factorial : ZMod p) * (((N + m).factorial : ℕ) : ZMod p) *
          ((m : ZMod p) * ((4 : ZMod p) ^ m * ((3 : ZMod p) * IN))) := by
          have h1m : (4 : ZMod p) ^ m * IN =
              (m : ZMod p) * ((4 : ZMod p) ^ m * ((3 : ZMod p) * IN)) := by
            calc (4 : ZMod p) ^ m * IN
                = 1 * ((4 : ZMod p) ^ m * IN) := (one_mul _).symm
              _ = ((3 : ZMod p) * (m : ZMod p)) * ((4 : ZMod p) ^ m * IN) := by rw [← h3m_z]
              _ = (m : ZMod p) * ((4 : ZMod p) ^ m * ((3 : ZMod p) * IN)) := by ring
          rw [← h1m]
    _ = ((2 * m).factorial : ZMod p) * (((N + m).factorial : ℕ) : ZMod p) *
          ((m : ZMod p) * (2 * (((m - 1).factorial : ℕ) : ZMod p) * (N.factorial : ZMod p) *
            (((N + m).factorial : ℕ) : ZMod p)⁻¹)) := by rw [h3IN_4m]
    _ = 2 * ((m : ZMod p) * (((m - 1).factorial : ℕ) : ZMod p)) *
          (((2 * m).factorial : ZMod p) * (N.factorial : ZMod p)) *
          ((((N + m).factorial : ℕ) : ZMod p) * (((N + m).factorial : ℕ) : ZMod p)⁻¹) := by ring
    _ = 2 * (m.factorial : ZMod p) *
          ((4 : ZMod p) ^ m * (m.factorial : ZMod p) * ((N + m).factorial : ZMod p)) * 1 := by
          rw [← hm_fac, hfac_cong, mul_inv_cancel₀ hNm_ne0]
    _ = ((4 : ZMod p) ^ m * (m.factorial : ZMod p) ^ 2 * (((N + m).factorial : ℕ) : ZMod p)) * 2 := by
          ring

/--
**Main Theorem (`[CLASS-A]` Full Kernel-Verified Proof of `OeisA208425.conjecture_3`):**
For any prime `p ≡ 2 (mod 3)`,
`∑_{k=0}^{p-1} a(k) ≡ 2p / C(2(p+1)/3, (p+1)/3) (mod p^2)`
(in the exact upstream `ℚ.num % p^2 = 0` formulation).
-/
theorem conjecture_3 (p : ℕ) (hp : p.Prime) (hmod : p % 3 = 2) :
    ((∑ k ∈ Finset.range p, (a k : ℚ)) -
      (2 * p : ℚ) / ((2 * (p + 1) / 3).choose ((p + 1) / 3) : ℚ)).num % (p ^ 2 : ℤ) = 0 := by
  by_cases hp2 : p = 2
  · subst hp2
    norm_num [a, Finset.sum_range_succ]
  · have hp5 : 5 ≤ p := by
      have hge := hp.two_le
      have hne3 : p ≠ 3 := by intro h; subst h; omega
      have hne4 : p ≠ 4 := by intro h; subst h; exact absurd hp (by decide)
      omega
    have : Fact p.Prime := ⟨hp⟩
    have hp_odd : Odd p := hp.odd_of_ne_two hp2
    set N := (p - 1) / 2
    set m := (p + 1) / 3
    set B : ℕ := (2 * m).choose m
    have h2m_eq : 2 * (p + 1) / 3 = 2 * m := by omega
    rw [h2m_eq]
    have hB_pos : 0 < B := Nat.choose_pos (by omega)
    have hB_ndvd : ¬ p ∣ B := by
      intro hd
      have hd_fac : p ∣ (2 * m).factorial := by
        have hnat := Nat.choose_mul_factorial_mul_factorial (show m ≤ 2 * m by omega)
        rw [← hnat]
        exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hd _) _
      have := hp.dvd_factorial.mp hd_fac
      omega
    have hcop_pB : Nat.Coprime (p ^ 2) B :=
      (hp.coprime_iff_not_dvd.mpr hB_ndvd).pow_left 2
    -- Show p ∣ ∑_{k < p} a(k) and compute the quotient modulo p
    set S : ℕ := ∑ k ∈ Finset.range p, a k
    have hS_half : S = ∑ k ∈ Finset.range (N + 1), termT p k := sum_a_eq_sum_half hp.one_le
    have hterm_dvd : ∀ k ∈ Finset.range (N + 1), p ∣ termT p k := by
      intro k hk
      rw [Finset.mem_range] at hk
      exact (termT_dvd_and_quot_zmod (by omega : 2 * k < p) (by omega : 3 * k + 1 ≠ p)).1
    set Qnat : ℕ := ∑ k ∈ Finset.range (N + 1), termT p k / p
    have hS_eq_pQ : S = p * Qnat := by
      rw [hS_half, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k hk => (Nat.mul_div_cancel' (hterm_dvd k hk)).symm
    have hQnat_zmod : (Qnat : ZMod p) =
        ∑ k ∈ Finset.range (N + 1),
          (N.choose k : ZMod p) * (-4 : ZMod p) ^ k * ((3 * k + 1 : ℕ) : ZMod p)⁻¹ := by
      dsimp only [Qnat]
      rw [Nat.cast_sum]
      refine Finset.sum_congr rfl fun k hk => ?_
      rw [Finset.mem_range] at hk
      rw [(termT_dvd_and_quot_zmod (by omega : 2 * k < p) (by omega : 3 * k + 1 ≠ p)).2,
        centralBinom_eq_half_choose_zmod hp_odd k (by omega)]
      ring
    -- Show (p ^ 2 : ℤ) ∣ (B : ℤ) * (S : ℤ) - 2 * (p : ℤ)
    have hBQ_sub_2 : (p : ℤ) ∣ ((B : ℤ) * (Qnat : ℤ) - 2) := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      push_cast
      rw [hQnat_zmod, B_mul_IN_eq_two hmod hp5, sub_self]
    have hp2_dvd_num : (p ^ 2 : ℤ) ∣ ((B : ℤ) * (S : ℤ) - 2 * (p : ℤ)) := by
      obtain ⟨t, ht⟩ := hBQ_sub_2
      refine ⟨t, ?_⟩
      have hS_int : (S : ℤ) = (p : ℤ) * (Qnat : ℤ) := by exact_mod_cast hS_eq_pQ
      rw [hS_int]
      calc (B : ℤ) * ((p : ℤ) * (Qnat : ℤ)) - 2 * (p : ℤ)
          = (p : ℤ) * ((B : ℤ) * (Qnat : ℤ) - 2) := by ring
        _ = (p : ℤ) * ((p : ℤ) * t) := by rw [ht]
        _ = (p ^ 2 : ℤ) * t := by ring
    -- Relate q.num * B = (B * S - 2 * p) * q.den via Rat.num_divInt_den
    set q : ℚ := (∑ k ∈ Finset.range p, (a k : ℚ)) - (2 * p : ℚ) / (B : ℚ)
    have hq_rat : q = (((B : ℤ) * (S : ℤ) - 2 * (p : ℤ) : ℤ) : ℚ) / (B : ℚ) := by
      have hS_q : (∑ k ∈ Finset.range p, (a k : ℚ)) = (S : ℚ) := by
        dsimp only [S]; push_cast; rfl
      have hB_qne : (B : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hB_pos.ne'
      dsimp only [q]
      rw [hS_q, eq_div_iff hB_qne, sub_mul, div_mul_cancel₀ _ hB_qne]
      push_cast
      ring
    have hq_num_den : (q.num : ℚ) / (q.den : ℚ) = q := by
      rw [← Int.cast_natCast q.den, ← Rat.divInt_eq_div, Rat.num_divInt_den]
    have hcross_q : ((q.num * (B : ℤ) : ℤ) : ℚ) =
        ((((B : ℤ) * (S : ℤ) - 2 * (p : ℤ)) * (q.den : ℤ) : ℤ) : ℚ) := by
      have hB_qne : (B : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hB_pos.ne'
      have hden_qne : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_ne_zero
      have heq_div : (q.num : ℚ) / (q.den : ℚ) =
          (((B : ℤ) * (S : ℤ) - 2 * (p : ℤ) : ℤ) : ℚ) / (B : ℚ) := hq_num_den.trans hq_rat
      calc ((q.num * (B : ℤ) : ℤ) : ℚ)
          = ((q.num : ℚ) / (q.den : ℚ)) * (q.den : ℚ) * (B : ℚ) := by
              rw [div_mul_cancel₀ _ hden_qne]; push_cast; rfl
        _ = ((((B : ℤ) * (S : ℤ) - 2 * (p : ℤ) : ℤ) : ℚ) / (B : ℚ)) * (q.den : ℚ) * (B : ℚ) := by
              rw [heq_div]
        _ = ((((B : ℤ) * (S : ℤ) - 2 * (p : ℤ) : ℤ) : ℚ) / (B : ℚ)) * (B : ℚ) * (q.den : ℚ) := by ring
        _ = ((((B : ℤ) * (S : ℤ) - 2 * (p : ℤ)) * (q.den : ℤ) : ℤ) : ℚ) := by
              rw [div_mul_cancel₀ _ hB_qne]; push_cast; ring
    have hcross : q.num * (B : ℤ) = ((B : ℤ) * (S : ℤ) - 2 * (p : ℤ)) * (q.den : ℤ) :=
      Rat.intCast_injective hcross_q
    have hp2_dvd_mul : (p ^ 2 : ℤ) ∣ q.num * (B : ℤ) := by
      rw [hcross]
      exact dvd_mul_of_dvd_left hp2_dvd_num _
    have hp2_dvd_abs : p ^ 2 ∣ q.num.natAbs * B := by
      have h1 : ((p ^ 2 : ℕ) : ℤ) ∣ q.num * (B : ℤ) := by exact_mod_cast hp2_dvd_mul
      have h2 := Int.natCast_dvd.mp h1
      simpa [Int.natAbs_mul] using h2
    have hp2_dvd_qnum_abs : p ^ 2 ∣ q.num.natAbs := hcop_pB.dvd_of_dvd_mul_right hp2_dvd_abs
    have hp2_dvd_qnum : (p ^ 2 : ℤ) ∣ q.num := by
      have h1 : ((p ^ 2 : ℕ) : ℤ) ∣ q.num := Int.natCast_dvd.mpr hp2_dvd_qnum_abs
      exact_mod_cast h1
    exact Int.emod_eq_zero_of_dvd hp2_dvd_qnum

end OeisA208425C3

#print axioms OeisA208425C3.conjecture_3
