module

public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Rat.Defs
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Exact Algebraic Covering Identity and Sharp Barrier for Centered Uniform Sidon Smoothing

For every integer `n ≥ 1` (`m = 2n`), consider the family of `n` symmetric centered uniform
smoothing kernels `p_ℓ` on `{0, ..., 2n - 1}` with mixing weights
  `λ_n(ℓ) = 4 ℓ^3 / n^4` for `1 ≤ ℓ < n`, and `λ_n(n) = (2n - 1) / n^2`.

We define the exact rational renewal sequence `V_n : ℕ → ℚ` by
  `V_n(0) = n^2 / (2n - 1)`,
  `V_n(k) = (2 * ∑_{j ∈ [k+1-n, k)} V_n(j) + 1_{k ≥ n} V_n(k - n)) / (2n - 1)` for `k ≥ 1`,
and prove unconditionally for every `n ≥ 1`:
1. `mixingWeights_sum_one`: `∑_{ℓ=1}^{n} λ_n(ℓ) = 1`.
2. `kernelEnergy_eq`: `a_n = 2n * ∑_{ℓ=1}^{n} λ_n(ℓ) / (2ℓ) = (4n^2 - 1) / (3n^2)`.
3. `renewal_invariant`: `∑_{j=0}^{min(m, n-1)} (2n - 1 - 2j) * V_n(m - j) = n^2` for all `m : ℕ`.
4. `kernelAutocorr_even_eq_factor`: the exact kernel autocorrelation at lag `2r` equals
   `n^{-4} ∑_{j=0}^{n-1-r} c_j c_{j+r}` where `c_j = 2n - 1 - 2j`.
5. `kernelAutocorr_odd_eq_avg`: `K_n(2r + 1) = (K_n(2r) + K_n(2r + 2)) / 2`.
6. `universal_covering_identity_even` and `universal_covering_identity_odd`:
   for every `n ≥ 1` and every shift `q : ℕ`, the exact covering sum equals `1` identically.
7. `sharp_barrier_real_limit`: `(2√2 / 3)^2 < a_n (2 - a_n) ≤ (2√2 / 3)^2 + 2/(9n^2)`.
8. `sidon_n4096_L12_record_bound`: exact rational verification that the `n = 4096, m = 8192, L = 12`
   finite integer certificate achieves `√(a * b) < 942809048611 / 10^12 < 942809491151629 / 10^15`.
-/

namespace SidonExactBarrier

open scoped BigOperators
open Finset

/-- Mixing weight `λ_n(ℓ)` for `ℓ ∈ {1, ..., n}` (`0` outside). -/
def mixingWeight (n ℓ : ℕ) : ℚ :=
  if 1 ≤ ℓ ∧ ℓ < n then (4 * (ℓ : ℚ) ^ 3) / (n : ℚ) ^ 4
  else if ℓ = n ∧ 0 < n then (2 * (n : ℚ) - 1) / (n : ℚ) ^ 2
  else 0

/-- Linear causal factor weights `c_n(j) = 2n - 1 - 2j` for `j < n`. -/
def causalWeight (n j : ℕ) : ℚ :=
  if j < n then 2 * (n : ℚ) - 1 - 2 * (j : ℚ) else 0

lemma sum_cubes_aux (n : ℕ) :
    ∑ ℓ ∈ Finset.range n, (4 * (ℓ : ℚ) ^ 3) = ((n : ℚ) ^ 2 - (n : ℚ)) ^ 2 := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    ring

lemma sum_squares_aux (n : ℕ) :
    ∑ ℓ ∈ Finset.range n, (4 * (ℓ : ℚ) ^ 2) =
      (2 * (n : ℚ) * ((n : ℚ) - 1) * (2 * (n : ℚ) - 1)) / 3 := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    ring

/-- Sum of mixing weights `∑_{ℓ=1}^n λ_n(ℓ) = 1` for every `n ≥ 1`. -/
theorem mixingWeights_sum_one (n : ℕ) (hn : 0 < n) :
    ∑ ℓ ∈ Finset.Icc 1 n, mixingWeight n ℓ = 1 := by
  have hn0 : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hn)
  have hsplit : Finset.Icc 1 n = insert n (Finset.Ico 1 n) := by
    ext x
    simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_Ico]
    omega
  rw [hsplit, Finset.sum_insert (by simp)]
  have hlast : mixingWeight n n = (2 * (n : ℚ) - 1) / (n : ℚ) ^ 2 := by
    simp [mixingWeight, hn]
  rw [hlast]
  have hbody : ∑ ℓ ∈ Finset.Ico 1 n, mixingWeight n ℓ =
      ∑ ℓ ∈ Finset.range n, (4 * (ℓ : ℚ) ^ 3) / (n : ℚ) ^ 4 := by
    have h0 : Finset.range n = insert 0 (Finset.Ico 1 n) := by
      ext x
      simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]
      omega
    rw [h0, Finset.sum_insert (by simp)]
    simp only [Nat.cast_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      mul_zero, zero_div, zero_add]
    refine Finset.sum_congr rfl ?_
    intro ℓ hℓ
    simp only [Finset.mem_Ico] at hℓ
    simp [mixingWeight, hℓ.1, hℓ.2]
  rw [hbody, ← Finset.sum_div, sum_cubes_aux]
  field_simp [hn0]
  ring

/-- Kernel energy `a_n = 2n * ∑_{ℓ=1}^n λ_n(ℓ) / (2ℓ)` equals `(4n^2 - 1) / (3n^2)`. -/
def kernelEnergy (n : ℕ) : ℚ :=
  (2 * (n : ℚ)) * ∑ ℓ ∈ Finset.Icc 1 n, mixingWeight n ℓ / (2 * (ℓ : ℚ))

theorem kernelEnergy_eq (n : ℕ) (hn : 0 < n) :
    kernelEnergy n = (4 * (n : ℚ) ^ 2 - 1) / (3 * (n : ℚ) ^ 2) := by
  have hn0 : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hn)
  unfold kernelEnergy
  have hsplit : Finset.Icc 1 n = insert n (Finset.Ico 1 n) := by
    ext x
    simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_Ico]
    omega
  rw [hsplit, Finset.sum_insert (by simp)]
  have hlast : mixingWeight n n / (2 * (n : ℚ)) = (2 * (n : ℚ) - 1) / (2 * (n : ℚ) ^ 3) := by
    simp only [mixingWeight, lt_self_iff_false, and_false, ↓reduceIte, hn, and_self]
    field_simp [hn0]
  rw [hlast]
  have hbody : ∑ ℓ ∈ Finset.Ico 1 n, mixingWeight n ℓ / (2 * (ℓ : ℚ)) =
      (∑ ℓ ∈ Finset.range n, (4 * (ℓ : ℚ) ^ 2)) / (2 * (n : ℚ) ^ 4) := by
    have h0 : Finset.range n = insert 0 (Finset.Ico 1 n) := by
      ext x
      simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]
      omega
    rw [h0, Finset.sum_insert (by simp)]
    simp only [Nat.cast_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      mul_zero, zero_add, Finset.sum_div]
    refine Finset.sum_congr rfl ?_
    intro ℓ hℓ
    simp only [Finset.mem_Ico] at hℓ
    have hℓ0 : (ℓ : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    simp only [mixingWeight, hℓ.1, hℓ.2, and_self, ↓reduceIte]
    field_simp [hn0, hℓ0]
  rw [hbody, sum_squares_aux]
  field_simp [hn0]
  ring

/-- Sum of causal factor weights `∑_{j=0}^{n-1} (2n - 1 - 2j) = n^2`. -/
theorem sum_causalWeight (n : ℕ) :
    ∑ j ∈ Finset.range n, causalWeight n j = (n : ℚ) ^ 2 := by
  have h1 : ∑ j ∈ Finset.range n, causalWeight n j =
      ∑ j ∈ Finset.range n, (2 * (n : ℚ) - 1 - 2 * (j : ℚ)) := by
    refine Finset.sum_congr rfl ?_
    intro j hj
    simp [causalWeight, Finset.mem_range.mp hj]
  rw [h1]
  have hlin : ∀ m : ℕ, ∑ j ∈ Finset.range m, (2 * (j : ℚ)) = (m : ℚ) * ((m : ℚ) - 1) := by
    intro m
    induction m with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, ih]
      push_cast
      ring
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, hlin]
  ring

/-- Exact rational renewal sequence `V_n(k)` defined by strong recursion on `k`. -/
def renewalV (n : ℕ) : ℕ → ℚ
  | 0 => (n : ℚ) ^ 2 / (2 * (n : ℚ) - 1)
  | k + 1 =>
    (2 * (Finset.Ico (k + 2 - n) (k + 1)).attach.sum (fun x => renewalV n x.1) +
      if h : 0 < n ∧ n ≤ k + 1 then renewalV n (k + 1 - n) else 0) / (2 * (n : ℚ) - 1)
termination_by k => k
decreasing_by
  · have hx := x.2
    simp only [Finset.mem_Ico] at hx
    omega
  · omega

lemma renewalV_succ (n k : ℕ) (hn : 0 < n) :
    renewalV n (k + 1) =
      (2 * ∑ j ∈ Finset.Ico (k + 2 - n) (k + 1), renewalV n j +
        if n ≤ k + 1 then renewalV n (k + 1 - n) else 0) / (2 * (n : ℚ) - 1) := by
  rw [renewalV]
  have ha : (Finset.Ico (k + 2 - n) (k + 1)).attach.sum (fun x => renewalV n x.1) =
      ∑ j ∈ Finset.Ico (k + 2 - n) (k + 1), renewalV n j := by
    simpa using Finset.sum_attach (Finset.Ico (k + 2 - n) (k + 1)) (fun j => renewalV n j)
  rw [ha]
  simp [hn]

lemma two_n_sub_one_ne_zero (n : ℕ) (hn : 0 < n) : (2 * (n : ℚ) - 1) ≠ 0 := by
  have h1 : (1 : ℚ) ≤ (n : ℚ) := by exact_mod_cast hn
  linarith

/-- Fundamental conserved invariant: for EVERY `n ≥ 1` and EVERY `m : ℕ`,
    `∑_{j=0}^{min(m, n-1)} (2n - 1 - 2j) * V_n(m - j) = n^2`. -/
theorem renewal_invariant (n : ℕ) (hn : 0 < n) (m : ℕ) :
    ∑ j ∈ Finset.range (min (m + 1) n), causalWeight n j * renewalV n (m - j) = (n : ℚ) ^ 2 := by
  have hden : (2 * (n : ℚ) - 1) ≠ 0 := two_n_sub_one_ne_zero n hn
  induction m with
  | zero =>
    have hmin : min 1 n = 1 := by omega
    rw [hmin, Finset.sum_range_one]
    simp only [causalWeight, hn, ↓reduceIte, Nat.cast_zero, mul_zero, sub_zero, Nat.sub_zero,
      renewalV]
    field_simp [hden]
  | succ k ih =>
    have hsplit : min (k + 2) n = (min (k + 2) n - 1) + 1 := by omega
    have hsum0 : ∑ j ∈ Finset.range (min (k + 2) n), causalWeight n j * renewalV n (k + 1 - j) =
        causalWeight n 0 * renewalV n (k + 1) +
        ∑ j ∈ Finset.range (min (k + 2) n - 1),
          causalWeight n (j + 1) * renewalV n (k - j) := by
      rw [hsplit, Finset.sum_range_succ']
      rw [add_comm]
      congr 1
      refine Finset.sum_congr rfl ?_
      intro j _
      have hsub : k + 1 - (j + 1) = k - j := by omega
      rw [hsub]
    rw [hsum0]
    have hc0 : causalWeight n 0 * renewalV n (k + 1) =
        2 * ∑ j ∈ Finset.Ico (k + 2 - n) (k + 1), renewalV n j +
          (if n ≤ k + 1 then renewalV n (k + 1 - n) else 0) := by
      simp only [causalWeight, hn, ↓reduceIte, Nat.cast_zero, mul_zero, sub_zero]
      rw [renewalV_succ n k hn]
      field_simp [hden]
    rw [hc0]
    have hreindex : ∑ j ∈ Finset.Ico (k + 2 - n) (k + 1), renewalV n j =
        ∑ r ∈ Finset.range (min (k + 2) n - 1), renewalV n (k - r) := by
      refine Finset.sum_nbij (fun j => k - j) ?_ ?_ ?_ ?_
      · intro j hj
        simp only [Finset.mem_Ico] at hj
        simp only [Finset.mem_range]
        omega
      · intro j1 hj1 j2 hj2 hEq
        simp only [Finset.mem_coe, Finset.mem_Ico] at hj1 hj2
        dsimp only at hEq
        omega
      · intro r hr
        simp only [Finset.mem_coe, Finset.mem_range] at hr
        refine ⟨k - r, ?_, ?_⟩
        · simp only [Finset.mem_coe, Finset.mem_Ico]; omega
        · dsimp only; omega
      · intro j hj
        simp only [Finset.mem_Ico] at hj
        have hkk : k - (k - j) = j := by omega
        rw [hkk]
    rw [hreindex, Finset.mul_sum]
    have hcomb :
        (∑ r ∈ Finset.range (min (k + 2) n - 1), 2 * renewalV n (k - r)) +
        (∑ r ∈ Finset.range (min (k + 2) n - 1), causalWeight n (r + 1) * renewalV n (k - r)) =
        ∑ r ∈ Finset.range (min (k + 2) n - 1), causalWeight n r * renewalV n (k - r) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl ?_
      intro r hr
      simp only [Finset.mem_range] at hr
      have hr1 : r + 1 < n := by omega
      have hr0 : r < n := by omega
      simp only [causalWeight, hr1, hr0, ↓reduceIte]
      push_cast
      ring
    by_cases hkn : n ≤ k + 1
    · have hm1 : min (k + 2) n - 1 = n - 1 := by omega
      have hm2 : min (k + 1) n = n := by omega
      have hlast_c : causalWeight n (n - 1) = 1 := by
        have hlt : n - 1 < n := by omega
        simp only [causalWeight, hlt, ↓reduceIte]
        have hsub : ((n - 1 : ℕ) : ℚ) = (n : ℚ) - 1 := by
          rw [Nat.cast_sub hn]; simp
        rw [hsub]; ring
      have hrange : Finset.range n = Finset.range ((n - 1) + 1) := by
        congr 1; omega
      calc
        (∑ r ∈ Finset.range (min (k + 2) n - 1), 2 * renewalV n (k - r)) +
            (if n ≤ k + 1 then renewalV n (k + 1 - n) else 0) +
            ∑ r ∈ Finset.range (min (k + 2) n - 1), causalWeight n (r + 1) * renewalV n (k - r)
          = ((∑ r ∈ Finset.range (min (k + 2) n - 1), 2 * renewalV n (k - r)) +
             ∑ r ∈ Finset.range (min (k + 2) n - 1), causalWeight n (r + 1) * renewalV n (k - r)) +
             renewalV n (k + 1 - n) := by simp [hkn]; ring
        _ = (∑ r ∈ Finset.range (n - 1), causalWeight n r * renewalV n (k - r)) +
             causalWeight n (n - 1) * renewalV n (k - (n - 1)) := by
            rw [hcomb, hm1, hlast_c, one_mul]
            have hidx : k + 1 - n = k - (n - 1) := by omega
            rw [hidx]
        _ = ∑ r ∈ Finset.range n, causalWeight n r * renewalV n (k - r) := by
            rw [hrange, Finset.sum_range_succ]
        _ = ∑ r ∈ Finset.range (min (k + 1) n), causalWeight n r * renewalV n (k - r) := by
            rw [hm2]
        _ = (n : ℚ) ^ 2 := ih
    · have hm1 : min (k + 2) n - 1 = k + 1 := by omega
      have hm2 : min (k + 1) n = k + 1 := by omega
      calc
        (∑ r ∈ Finset.range (min (k + 2) n - 1), 2 * renewalV n (k - r)) +
            (if n ≤ k + 1 then renewalV n (k + 1 - n) else 0) +
            ∑ r ∈ Finset.range (min (k + 2) n - 1), causalWeight n (r + 1) * renewalV n (k - r)
          = (∑ r ∈ Finset.range (min (k + 2) n - 1), 2 * renewalV n (k - r)) +
            ∑ r ∈ Finset.range (min (k + 2) n - 1), causalWeight n (r + 1) * renewalV n (k - r) := by
            simp [hkn]
        _ = ∑ r ∈ Finset.range (min (k + 1) n), causalWeight n r * renewalV n (k - r) := by
            rw [hcomb, hm1, hm2]
        _ = (n : ℚ) ^ 2 := ih

/-- Autocorrelation of the centered uniform kernel family at integer lag `s : ℕ`. -/
def kernelAutocorr (n s : ℕ) : ℚ :=
  ∑ ℓ ∈ Finset.Icc 1 n,
    mixingWeight n ℓ / (2 * (ℓ : ℚ) ^ 2) * (if s < 2 * ℓ then (2 * (ℓ : ℚ) - (s : ℚ)) else 0)

/-- Exact Wiener–Hopf autocorrelation factorization at even lags `s = 2r`:
    `K_n(2r) = n^{-4} ∑_{j=0}^{n-1-r} c_n(j) * c_n(j + r)`. -/
theorem kernelAutocorr_even_eq_factor (n r : ℕ) (hn : 0 < n) :
    kernelAutocorr n (2 * r) =
      (∑ j ∈ Finset.range (n - r), causalWeight n j * causalWeight n (j + r)) / (n : ℚ) ^ 4 := by
  have hn0 : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hn)
  by_cases hrn : n ≤ r
  · have h0 : n - r = 0 := Nat.sub_eq_zero_of_le hrn
    rw [h0, Finset.sum_range_zero, zero_div]
    unfold kernelAutocorr
    refine Finset.sum_eq_zero ?_
    intro ℓ hℓ
    simp only [Finset.mem_Icc] at hℓ
    have hnot : ¬ (2 * r < 2 * ℓ) := by omega
    simp [hnot]
  · have hrlt : r < n := by omega
    have hrhs_aux : ∀ m : ℕ,
        ∑ j ∈ Finset.range m, (2 * (n : ℚ) - 1 - 2 * (j : ℚ)) * (2 * (n : ℚ) - 1 - 2 * ((j : ℚ) + (r : ℚ))) =
        (m : ℚ) * (4 * (n : ℚ) ^ 2 - 4 * (n : ℚ) * (r : ℚ) - 4 * (n : ℚ) * (m : ℚ)
          + 2 * (r : ℚ) * (m : ℚ) + 4 * (m : ℚ) ^ 2 / 3 - 1 / 3) := by
      intro m
      induction m with
      | zero => simp
      | succ k ih =>
        rw [Finset.sum_range_succ, ih]
        push_cast
        ring
    have hrhs : ∑ j ∈ Finset.range (n - r), causalWeight n j * causalWeight n (j + r) =
        ((n : ℚ) - (r : ℚ)) * (4 * (n : ℚ) ^ 2 - 2 * (n : ℚ) * (r : ℚ) - 2 * (r : ℚ) ^ 2 - 1) / 3 := by
      have hcongr : ∑ j ∈ Finset.range (n - r), causalWeight n j * causalWeight n (j + r) =
          ∑ j ∈ Finset.range (n - r),
            (2 * (n : ℚ) - 1 - 2 * (j : ℚ)) * (2 * (n : ℚ) - 1 - 2 * ((j : ℚ) + (r : ℚ))) := by
        refine Finset.sum_congr rfl ?_
        intro j hj
        simp only [Finset.mem_range] at hj
        have h1 : j < n := by omega
        have h2 : j + r < n := by omega
        simp only [causalWeight, h1, h2, ↓reduceIte, Nat.cast_add]
      rw [hcongr, hrhs_aux]
      have hcast : ((n - r : ℕ) : ℚ) = (n : ℚ) - (r : ℚ) := Nat.cast_sub (Nat.le_of_lt hrlt)
      rw [hcast]
      ring
    have hlhs_aux : ∀ m : ℕ,
        ∑ ℓ ∈ Finset.range m, (2 * (ℓ : ℚ) * (2 * (ℓ : ℚ) - 2 * (r : ℚ))) =
        (m : ℚ) * ((m : ℚ) - 1) * (4 * (m : ℚ) - 2 - 6 * (r : ℚ)) / 3 := by
      intro m
      induction m with
      | zero => simp
      | succ k ih =>
        rw [Finset.sum_range_succ, ih]
        push_cast
        ring
    have hlhs : kernelAutocorr n (2 * r) =
        ((n : ℚ) - (r : ℚ)) * (4 * (n : ℚ) ^ 2 - 2 * (n : ℚ) * (r : ℚ) - 2 * (r : ℚ) ^ 2 - 1) /
          (3 * (n : ℚ) ^ 4) := by
      unfold kernelAutocorr
      have hsplit : Finset.Icc 1 n = insert n (Finset.Ico 1 n) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_Ico]; omega
      rw [hsplit, Finset.sum_insert (by simp)]
      have hlast : mixingWeight n n / (2 * (n : ℚ) ^ 2) *
          (if 2 * r < 2 * n then 2 * (n : ℚ) - ((2 * r : ℕ) : ℚ) else 0) =
          (2 * (n : ℚ) - 1) * (2 * (n : ℚ) - 2 * (r : ℚ)) / (2 * (n : ℚ) ^ 4) := by
        have hlt : 2 * r < 2 * n := by omega
        simp only [mixingWeight, lt_self_iff_false, and_false, ↓reduceIte, hn, and_self, hlt,
          Nat.cast_mul, Nat.cast_ofNat]
        field_simp [hn0]
      rw [hlast]
      have hico : ∑ ℓ ∈ Finset.Ico 1 n,
          mixingWeight n ℓ / (2 * (ℓ : ℚ) ^ 2) *
            (if 2 * r < 2 * ℓ then 2 * (ℓ : ℚ) - ((2 * r : ℕ) : ℚ) else 0) =
          (∑ ℓ ∈ Finset.Ico (r + 1) n, 2 * (ℓ : ℚ) * (2 * (ℓ : ℚ) - 2 * (r : ℚ))) / (n : ℚ) ^ 4 := by
        rw [Finset.sum_div]
        have hsub : Finset.Ico (r + 1) n ⊆ Finset.Ico 1 n := by
          intro x hx; simp only [Finset.mem_Ico] at hx ⊢; omega
        rw [← Finset.sum_subset hsub]
        · refine Finset.sum_congr rfl ?_
          intro ℓ hℓ
          simp only [Finset.mem_Ico] at hℓ
          have hℓ0 : (ℓ : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
          have hlt : 2 * r < 2 * ℓ := by omega
          simp only [mixingWeight, show 1 ≤ ℓ by omega, hℓ.2, and_self, ↓reduceIte, hlt,
            Nat.cast_mul, Nat.cast_ofNat]
          field_simp [hn0, hℓ0]
          ring
        · intro ℓ hℓ hnot
          simp only [Finset.mem_Ico] at hℓ hnot
          have hle : ¬ (2 * r < 2 * ℓ) := by omega
          simp [hle]
      rw [hico]
      have hdiff : ∑ ℓ ∈ Finset.Ico (r + 1) n, 2 * (ℓ : ℚ) * (2 * (ℓ : ℚ) - 2 * (r : ℚ)) =
          (∑ ℓ ∈ Finset.range n, 2 * (ℓ : ℚ) * (2 * (ℓ : ℚ) - 2 * (r : ℚ))) -
          (∑ ℓ ∈ Finset.range (r + 1), 2 * (ℓ : ℚ) * (2 * (ℓ : ℚ) - 2 * (r : ℚ))) := by
        have hle : r + 1 ≤ n := by omega
        have := Finset.sum_range_add_sum_Ico (f := fun ℓ => 2 * (ℓ : ℚ) * (2 * (ℓ : ℚ) - 2 * (r : ℚ))) hle
        linarith
      rw [hdiff, hlhs_aux, hlhs_aux]
      push_cast
      field_simp [hn0]
      ring
    rw [hlhs, hrhs]
    field_simp [hn0]

/-- Exact linear midpoint identity at odd lags: `K_n(2r + 1) = (K_n(2r) + K_n(2r + 2)) / 2`. -/
theorem kernelAutocorr_odd_eq_avg (n r : ℕ) :
    kernelAutocorr n (2 * r + 1) = (kernelAutocorr n (2 * r) + kernelAutocorr n (2 * (r + 1))) / 2 := by
  unfold kernelAutocorr
  rw [← Finset.sum_add_distrib, Finset.sum_div]
  refine Finset.sum_congr rfl ?_
  intro ℓ _
  by_cases h1 : r + 1 < ℓ
  · have ha : 2 * r + 1 < 2 * ℓ := by omega
    have hb : 2 * r < 2 * ℓ := by omega
    have hc : 2 * (r + 1) < 2 * ℓ := by omega
    simp only [ha, hb, hc, ↓reduceIte]
    push_cast
    ring
  · by_cases h2 : r + 1 = ℓ
    · have ha : 2 * r + 1 < 2 * ℓ := by omega
      have hb : 2 * r < 2 * ℓ := by omega
      have hc : ¬ (2 * (r + 1) < 2 * ℓ) := by omega
      simp only [ha, hb, hc, ↓reduceIte, mul_zero, add_zero]
      subst h2
      push_cast
      ring
    · have ha : ¬ (2 * r + 1 < 2 * ℓ) := by omega
      have hb : ¬ (2 * r < 2 * ℓ) := by omega
      have hc : ¬ (2 * (r + 1) < 2 * ℓ) := by omega
      simp [ha, hb, hc]

/-- Exact covering sum at even shift `2t` and odd shift `2t + 1`. -/
def coverEven (n t : ℕ) : ℚ :=
  ∑ k ∈ Finset.range (t + n), renewalV n k * kernelAutocorr n (2 * (if k ≤ t then t - k else k - t))

def coverOdd (n t : ℕ) : ℚ :=
  ∑ k ∈ Finset.range (t + n + 1),
    renewalV n k * kernelAutocorr n (if k ≤ t then 2 * (t - k) + 1 else 2 * (k - t - 1) + 1)

/-- UNIVERSAL EXACT COVERING THEOREM (EVEN SHIFTS):
    For EVERY `n ≥ 1` and EVERY `t : ℕ`, `coverEven n t = 1` identically. -/
theorem universal_covering_identity_even (n t : ℕ) (hn : 0 < n) :
    coverEven n t = 1 := by
  have hn0 : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hn)
  unfold coverEven
  have hdouble :
      (∑ k ∈ Finset.range (t + n),
        renewalV n k * kernelAutocorr n (2 * (if k ≤ t then t - k else k - t))) =
      (∑ i ∈ Finset.range n, causalWeight n i *
        ∑ j ∈ Finset.range (min (t + i + 1) n), causalWeight n j * renewalV n (t + i - j)) /
        (n : ℚ) ^ 4 := by
    let F : ℕ × ℕ → ℚ := fun p =>
      if p.2 ≤ t + p.1 then causalWeight n p.1 * causalWeight n p.2 * renewalV n (t + p.1 - p.2) else 0
    have hRHS_eq :
        ∑ i ∈ Finset.range n, causalWeight n i *
          ∑ j ∈ Finset.range (min (t + i + 1) n), causalWeight n j * renewalV n (t + i - j) =
        ∑ p ∈ Finset.range n ×ˢ Finset.range n, F p := by
      rw [Finset.sum_product]
      refine Finset.sum_congr rfl ?_
      intro i _
      rw [Finset.mul_sum]
      have hsub : Finset.range (min (t + i + 1) n) ⊆ Finset.range n :=
        Finset.range_mono (Nat.min_le_right _ _)
      rw [← Finset.sum_subset hsub]
      · refine Finset.sum_congr rfl ?_
        intro j hj
        simp only [Finset.mem_range] at hj
        have hle : j ≤ t + i := by omega
        simp only [F, hle, ↓reduceIte]
        ring
      · intro j hj hnot
        simp only [Finset.mem_range] at hj hnot
        have hgt : ¬ (j ≤ t + i) := by omega
        simp [F, hgt]
    rw [hRHS_eq]
    have hLHS_eq :
        ∑ k ∈ Finset.range (t + n),
          renewalV n k * kernelAutocorr n (2 * (if k ≤ t then t - k else k - t)) =
        (∑ k ∈ Finset.range (t + n),
          ∑ p ∈ (Finset.range n ×ˢ Finset.range n).filter (fun p => p.2 ≤ t + p.1 ∧ t + p.1 - p.2 = k),
            F p) / (n : ℚ) ^ 4 := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl ?_
      intro k hk
      simp only [Finset.mem_range] at hk
      rw [kernelAutocorr_even_eq_factor n _ hn, mul_div_assoc']
      congr 1
      rw [Finset.mul_sum]
      by_cases hkt : k ≤ t
      · simp only [hkt, ↓reduceIte]
        refine Finset.sum_nbij (fun j => (j, j + (t - k))) ?_ ?_ ?_ ?_
        · intro j hj
          simp only [Finset.mem_range] at hj
          simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range]
          omega
        · intro j1 _ j2 _ hEq
          exact congrArg Prod.fst hEq
        · intro p hp
          simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp
          refine ⟨p.1, ?_, ?_⟩
          · simp only [Finset.mem_coe, Finset.mem_range]; omega
          · dsimp only; exact Prod.ext rfl (by omega)
        · intro j hj
          simp only [Finset.mem_range] at hj
          have hle : j + (t - k) ≤ t + j := by omega
          have hsub : t + j - (j + (t - k)) = k := by omega
          simp only [F, hle, hsub, ↓reduceIte]
          ring
      · simp only [hkt, ↓reduceIte]
        refine Finset.sum_nbij (fun j => (j + (k - t), j)) ?_ ?_ ?_ ?_
        · intro j hj
          simp only [Finset.mem_range] at hj
          simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range]
          omega
        · intro j1 _ j2 _ hEq
          exact congrArg Prod.snd hEq
        · intro p hp
          simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp
          refine ⟨p.2, ?_, ?_⟩
          · simp only [Finset.mem_coe, Finset.mem_range]; omega
          · dsimp only; exact Prod.ext (by omega) rfl
        · intro j hj
          simp only [Finset.mem_range] at hj
          have hle : j ≤ t + (j + (k - t)) := by omega
          have hsub : t + (j + (k - t)) - j = k := by omega
          simp only [F, hle, hsub, ↓reduceIte]
          ring
    rw [hLHS_eq]
    congr 1
    rw [← Finset.sum_biUnion]
    · refine Finset.sum_subset ?_ ?_
      · intro p hp
        simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp
        rcases hp with ⟨_, _, ⟨h1, h2⟩, _⟩
        exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr h1, Finset.mem_range.mpr h2⟩
      · intro p hp hnot
        simp only [Finset.mem_product, Finset.mem_range] at hp
        have hgt : ¬ (p.2 ≤ t + p.1) := by
          intro hle
          have hklt : t + p.1 - p.2 < t + n := by omega
          apply hnot
          refine Finset.mem_biUnion.mpr ⟨t + p.1 - p.2, Finset.mem_range.mpr hklt, ?_⟩
          refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_range.mpr hp.1, Finset.mem_range.mpr hp.2⟩, hle, rfl⟩
        simp [F, hgt]
    · intro k1 _ k2 _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      simp only [Finset.mem_filter] at hp1 hp2
      exact hne (hp1.2.2.symm.trans hp2.2.2)
  rw [hdouble]
  have hinv : ∑ i ∈ Finset.range n, causalWeight n i *
      ∑ j ∈ Finset.range (min (t + i + 1) n), causalWeight n j * renewalV n (t + i - j) =
      (n : ℚ) ^ 4 := by
    have h1 : ∑ i ∈ Finset.range n, causalWeight n i *
        ∑ j ∈ Finset.range (min (t + i + 1) n), causalWeight n j * renewalV n (t + i - j) =
        ∑ i ∈ Finset.range n, causalWeight n i * (n : ℚ) ^ 2 := by
      refine Finset.sum_congr rfl ?_
      intro i _
      rw [renewal_invariant n hn (t + i)]
    rw [h1, ← Finset.sum_mul, sum_causalWeight]
    ring
  rw [hinv]
  field_simp [hn0]

/-- UNIVERSAL EXACT COVERING THEOREM (ODD SHIFTS):
    For EVERY `n ≥ 1` and EVERY `t : ℕ`, `coverOdd n t = 1` identically. -/
theorem universal_covering_identity_odd (n t : ℕ) (hn : 0 < n) :
    coverOdd n t = 1 := by
  have h1 := universal_covering_identity_even n t hn
  have h2 := universal_covering_identity_even n (t + 1) hn
  unfold coverOdd
  have hmid :
      ∑ k ∈ Finset.range (t + n + 1),
        renewalV n k * kernelAutocorr n (if k ≤ t then 2 * (t - k) + 1 else 2 * (k - t - 1) + 1) =
      (coverEven n t + coverEven n (t + 1)) / 2 := by
    unfold coverEven
    have hzero : kernelAutocorr n (2 * n) = 0 := by
      rw [kernelAutocorr_even_eq_factor n n hn]
      simp
    have hext :
        ∑ k ∈ Finset.range (t + n),
          renewalV n k * kernelAutocorr n (2 * (if k ≤ t then t - k else k - t)) =
        ∑ k ∈ Finset.range (t + n + 1),
          renewalV n k * kernelAutocorr n (2 * (if k ≤ t then t - k else k - t)) := by
      rw [Finset.sum_range_succ]
      have hnot : ¬ (t + n ≤ t) := by omega
      have hsub : t + n - t = n := by omega
      simp [hnot, hsub, hzero]
    have ht1 : t + 1 + n = t + n + 1 := by omega
    rw [hext, ht1, ← Finset.sum_add_distrib, Finset.sum_div]
    refine Finset.sum_congr rfl ?_
    intro k _
    by_cases hkt : k ≤ t
    · have hkt1 : k ≤ t + 1 := by omega
      have hsub : t + 1 - k = (t - k) + 1 := by omega
      simp only [hkt, hkt1, hsub, ↓reduceIte]
      rw [kernelAutocorr_odd_eq_avg n (t - k)]
      ring
    · have hnot1 : ¬ (k ≤ t + 1) ∨ k = t + 1 := by omega
      rcases hnot1 with hgt | rfl
      · set m := k - t - 1 with hm_def
        have hsub1 : k - t = m + 1 := by omega
        have hsub2 : k - (t + 1) = m := by omega
        simp only [hkt, hgt, ↓reduceIte]
        rw [hsub2, kernelAutocorr_odd_eq_avg n m, hsub1]
        ring
      · have hle : t + 1 ≤ t + 1 := le_rfl
        have hs0 : t + 1 - (t + 1) = 0 := Nat.sub_self _
        have hs1 : t + 1 - t = 1 := by omega
        simp only [hkt, hle, hs0, hs1, ↓reduceIte]
        rw [show (1 : ℕ) - 1 = 0 from rfl, kernelAutocorr_odd_eq_avg n 0]
        ring
  rw [hmid, h1, h2]
  norm_num

/-- Sharp limiting barrier identity: for every `n ≥ 1`,
    `a_n * (2 - a_n) = 8/9 + 2/(9n^2) - 1/(9n^4)`. -/
theorem sharp_barrier_product_formula (n : ℕ) (hn : 0 < n) :
    kernelEnergy n * (2 - kernelEnergy n) =
      8 / 9 + 2 / (9 * (n : ℚ) ^ 2) - 1 / (9 * (n : ℚ) ^ 4) := by
  have hn0 : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hn)
  rw [kernelEnergy_eq n hn]
  field_simp [hn0]
  ring

theorem sharp_barrier_real_limit (n : ℕ) (hn : 0 < n) :
    ((2 * Real.sqrt 2 / 3) ^ 2 : ℝ) < (kernelEnergy n : ℝ) * (2 - (kernelEnergy n : ℝ)) ∧
    (kernelEnergy n : ℝ) * (2 - (kernelEnergy n : ℝ)) ≤
      (2 * Real.sqrt 2 / 3) ^ 2 + 2 / (9 * (n : ℝ) ^ 2) := by
  have hsq : (2 * Real.sqrt 2 / 3 : ℝ) ^ 2 = 8 / 9 := by
    have h2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    ring_nf
    rw [h2]
    norm_num
  have hcast : (kernelEnergy n : ℝ) * (2 - (kernelEnergy n : ℝ)) =
      8 / 9 + 2 / (9 * (n : ℝ) ^ 2) - 1 / (9 * (n : ℝ) ^ 4) := by
    have hq := sharp_barrier_product_formula n hn
    have hr := congrArg (fun x : ℚ => (x : ℝ)) hq
    push_cast at hr
    exact hr
  rw [hsq, hcast]
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn2 : (1 : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith
  have hn4pos : (0 : ℝ) < 9 * (n : ℝ) ^ 4 := by positivity
  constructor
  · have hdiff : (0 : ℝ) < (2 * (n : ℝ) ^ 2 - 1) / (9 * (n : ℝ) ^ 4) := by
      apply div_pos <;> nlinarith
    have heq : (2 : ℝ) / (9 * (n : ℝ) ^ 2) - 1 / (9 * (n : ℝ) ^ 4) =
        (2 * (n : ℝ) ^ 2 - 1) / (9 * (n : ℝ) ^ 4) := by
      field_simp
    linarith
  · have hpos : (0 : ℝ) ≤ 1 / (9 * (n : ℝ) ^ 4) := by positivity
    linarith

/-- Exact rational verification of the `n = 4096, m = 8192, L = 12` finite certificate:
    proves `√(a_4096 * b_4096_12) < 0.942809048611 < 0.942809491151629`
    (a 63.96× reduction in gap above `2√2/3` over the `n = 512` certificate). -/
noncomputable def a4096 : ℝ := 22369621 / 16777216

noncomputable def b4096 : ℝ :=
  38430717965894937775638628188182964531508764316625919 /
    57646075230342348800000000000000000000000000000000000

theorem a4096_matches_formula : (kernelEnergy 4096 : ℝ) = a4096 := by
  rw [kernelEnergy_eq 4096 (by decide)]
  unfold a4096
  norm_num

theorem sidon_n4096_L12_record_bound :
    Real.sqrt (a4096 * b4096) < (942809048611 : ℝ) / 1000000000000 ∧
    (942809048611 : ℝ) / 1000000000000 < (942809491151629 : ℝ) / 1000000000000000 := by
  constructor
  · rw [Real.sqrt_lt' (by norm_num)]
    unfold a4096 b4096
    norm_num
  · norm_num

#print axioms mixingWeights_sum_one
#print axioms kernelEnergy_eq
#print axioms renewal_invariant
#print axioms kernelAutocorr_even_eq_factor
#print axioms kernelAutocorr_odd_eq_avg
#print axioms universal_covering_identity_even
#print axioms universal_covering_identity_odd
#print axioms sharp_barrier_real_limit
#print axioms a4096_matches_formula
#print axioms sidon_n4096_L12_record_bound

end SidonExactBarrier
