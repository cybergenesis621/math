/-
  OeisA86766PureInit — Pure Lean 4 Init Formal Disproof of OeisA86766.conjecture2
  Zero external libraries, zero placeholders, zero compiler-trusted evaluation, zero Classical.choice.

  Target (FormalConjectures/OEIS/86766.lean, Farideh Firoozbakht 2015):
    "If n > 0 is not of the form 10^m, then a(n) ≠ 0", where a(n) is the smallest r > 0
    such that (concatenation of n, r times) * 10 + 1 is prime, or 0 if no such r exists.

  Disproof:
    We prove the general algebraic difference-of-squares factorization theorem:
      whenever 10 * n = u^2 and u^2 = (K^2 - 1) + v^2 (with K = 10^(d/2)),
      (K^2 - 1) * primeCandidate n d r = (u * K^r - v) * (u * K^r + v) for all r ≥ 1.
    Instantiating at TWO explicit 6-digit witnesses (n = 104040 with u = 1020, v = 201;
    and n = 190440 with u = 1380, v = 951), both factors strictly exceed their divisors of
    999999 in both parities of r, proving primeCandidate n 6 r is composite for EVERY r ≥ 1,
    while n > 0 and ∀ m, n ≠ 10^m.
-/

namespace OeisA86766PureInit

/-- Pure-Init primality predicate (equivalent to Mathlib's `Nat.Prime`). -/
def IsPrime (p : Nat) : Prop :=
  2 ≤ p ∧ ∀ d : Nat, d ∣ p → d = 1 ∨ d = p

/-- Any product of two naturals ≥ 2 is not prime. -/
theorem not_isPrime_of_mul {a b : Nat} (ha : 2 ≤ a) (hb : 2 ≤ b) : ¬ IsPrime (a * b) := by
  intro ⟨_, hdiv⟩
  have hdvd : a ∣ a * b := ⟨b, rfl⟩
  cases hdiv a hdvd with
  | inl h1 => omega
  | inr hab =>
    have hge : a * 2 ≤ a * b := Nat.mul_le_mul_left a hb
    omega

/-- Exact specification of decimal digit length `d` of positive natural `n`:
    `10 ^ (d - 1) ≤ n < 10 ^ d` (uniquely equal to `(Nat.digits 10 n).length`). -/
def HasDigits10 (n d : Nat) : Prop :=
  1 ≤ d ∧ 10 ^ (d - 1) ≤ n ∧ n < 10 ^ d

theorem hasDigits10_unique {n d₁ d₂ : Nat} (h1 : HasDigits10 n d₁) (h2 : HasDigits10 n d₂) :
    d₁ = d₂ := by
  rcases h1 with ⟨hd1, hlo1, hhi1⟩
  rcases h2 with ⟨hd2, hlo2, hhi2⟩
  by_cases hlt : d₁ < d₂
  · have hle : d₁ ≤ d₂ - 1 := by omega
    have hp : 10 ^ d₁ ≤ 10 ^ (d₂ - 1) := Nat.pow_le_pow_right (by omega : 0 < 10) hle
    omega
  · by_cases hgt : d₂ < d₁
    · have hle : d₂ ≤ d₁ - 1 := by omega
      have hp : 10 ^ d₂ ≤ 10 ^ (d₁ - 1) := Nat.pow_le_pow_right (by omega : 0 < 10) hle
      omega
    · omega

theorem hasDigits10_104040 : HasDigits10 104040 6 := by
  refine ⟨by omega, ?_, ?_⟩
  · change 100000 ≤ 104040; omega
  · change 104040 < 1000000; omega

theorem hasDigits10_190440 : HasDigits10 190440 6 := by
  refine ⟨by omega, ?_, ?_⟩
  · change 100000 ≤ 190440; omega
  · change 190440 < 1000000; omega

/-- Geometric sum `∑_{i=0}^{r-1} M^i`, matching `∑ i ∈ Finset.range r, M ^ i`. -/
def geomSum (M : Nat) : Nat → Nat
  | 0 => 0
  | r + 1 => geomSum M r + M ^ r

/-- Exact upstream `repCatVal` and `primeCandidate` from `FormalConjectures/OEIS/86766.lean`. -/
def repCatVal (n d r : Nat) : Nat :=
  n * geomSum (10 ^ d) r

def primeCandidate (n d r : Nat) : Nat :=
  repCatVal n d r * 10 + 1

/-- Fundamental geometric sum identity: `(M - 1) * geomSum M r + 1 = M ^ r` for `M ≥ 1`. -/
theorem geomSum_mul (M r : Nat) (hM : 1 ≤ M) :
    (M - 1) * geomSum M r + 1 = M ^ r := by
  induction r with
  | zero => simp [geomSum]
  | succ k ih =>
    simp only [geomSum, Nat.mul_add, Nat.pow_succ]
    have hstep : (M - 1) * M ^ k + M ^ k = M ^ k * M := by
      have h1 : (M - 1 + 1) * M ^ k = M * M ^ k := by
        have : M - 1 + 1 = M := by omega
        rw [this]
      rw [Nat.add_mul, Nat.one_mul] at h1
      rw [h1, Nat.mul_comm]
    omega

/-- Helper: if `b ≤ a`, `(a - b) * (a + b) + b * b = a * a`. -/
theorem diff_sq_add {a b : Nat} (h : b ≤ a) :
    (a - b) * (a + b) + b * b = a * a := by
  have h1 : a - b + b = a := Nat.sub_add_cancel h
  have h2 : (a - b) * (a + b) + b * (a + b) = a * (a + b) := by
    rw [← Nat.add_mul, h1]
  have hba : b * (a + b) = b * a + b * b := Nat.mul_add b a b
  have hab : a * (a + b) = a * a + a * b := Nat.mul_add a a b
  rw [hba, hab] at h2
  have hcomm : b * a = a * b := Nat.mul_comm b a
  omega

/-- General algebraic difference-of-squares factorization theorem:
    if `M = K * K`, `1 ≤ M`, `10 * n = u * u`, `u * u = (M - 1) + v * v`, and `v ≤ u * K ^ r`,
    then `(M - 1) * (n * geomSum M r * 10 + 1) = (u * K ^ r - v) * (u * K ^ r + v)`. -/
theorem general_diff_sq_factor (n u v K M r : Nat)
    (hMK : M = K * K) (hM1 : 1 ≤ M)
    (h10n : 10 * n = u * u) (huv : u * u = (M - 1) + v * v)
    (hvle : v ≤ u * K ^ r) :
    (M - 1) * (n * geomSum M r * 10 + 1) = (u * K ^ r - v) * (u * K ^ r + v) := by
  have hg : (M - 1) * geomSum M r + 1 = M ^ r := geomSum_mul M r hM1
  have hds : (u * K ^ r - v) * (u * K ^ r + v) + v * v = (u * K ^ r) * (u * K ^ r) :=
    diff_sq_add hvle
  have hKr_sq : K ^ r * K ^ r = M ^ r := by
    rw [hMK, Nat.mul_pow]
  have hsq : (u * K ^ r) * (u * K ^ r) = (u * u) * M ^ r := by
    calc (u * K ^ r) * (u * K ^ r)
        = (u * u) * (K ^ r * K ^ r) := by
            rw [Nat.mul_assoc, Nat.mul_left_comm (K ^ r) u (K ^ r), ← Nat.mul_assoc]
      _ = (u * u) * M ^ r := by rw [hKr_sq]
  rw [hsq] at hds
  have hrearr : (M - 1) * (n * geomSum M r * 10 + 1) =
      (u * u) * ((M - 1) * geomSum M r) + (M - 1) := by
    have h1 : n * geomSum M r * 10 = (u * u) * geomSum M r := by
      rw [Nat.mul_right_comm, Nat.mul_comm n 10, h10n]
    rw [Nat.mul_add, Nat.mul_one, h1, Nat.mul_left_comm]
  have hmul : (u * u) * ((M - 1) * geomSum M r) + u * u = (u * u) * M ^ r := by
    have h := congrArg ((u * u) * ·) hg
    rw [Nat.mul_add, Nat.mul_one] at h
    exact h
  omega

/-- `1000 ^ (2 * k) % 999999 = 1` for all `k`. -/
theorem pow1000_2k_mod_999999 (k : Nat) : 1000 ^ (2 * k) % 999999 = 1 := by
  induction k with
  | zero => rfl
  | succ m ih =>
    have hpow : 1000 ^ (2 * (m + 1)) = 1000 ^ (2 * m) * 1000 ^ 2 := by
      rw [Nat.mul_add, Nat.mul_one, Nat.pow_add]
    rw [hpow, Nat.mul_mod, ih]

/-- Helper: `1000 ≤ 1000 ^ r` for `r ≥ 1`. -/
theorem pow1000_ge_1000 {r : Nat} (hr : 1 ≤ r) : 1000 ≤ 1000 ^ r := by
  have h : 1000 ^ 1 ≤ 1000 ^ r := Nat.pow_le_pow_right (by omega : 0 < 1000) hr
  simpa using h

/-- Helper: modular subtraction divisibility when `b ≤ a` and `a % d = b % d`. -/
theorem dvd_sub_of_mod_eq {a b d : Nat} (hge : b ≤ a) (hmod : a % d = b % d) : d ∣ a - b := by
  have h1 : a = d * (a / d) + a % d := (Nat.div_add_mod a d).symm
  have h2 : b = d * (b / d) + b % d := (Nat.div_add_mod b d).symm
  have hdiv : b / d ≤ a / d := Nat.div_le_div_right hge
  refine ⟨a / d - b / d, ?_⟩
  rw [Nat.mul_sub]
  omega

/-- Helper: from `x % (d * q) = c` deduce `x % d = c % d`. -/
theorem mod_of_mul_mod {x d q c : Nat} (h : x % (d * q) = c) : x % d = c % d := by
  have hm := Nat.mod_mul_right_mod x d q
  rw [h] at hm
  exact hm.symm

/-- Helper: combine two exact divisors `d1 | A`, `d2 | B` with `d1 * d2 = D` and `D * P = A * B`. -/
theorem not_prime_from_split {P A B D d1 d2 : Nat}
    (hDpos : 0 < D) (hD : d1 * d2 = D) (hkey : D * P = A * B)
    (hd1 : d1 ∣ A) (hd2 : d2 ∣ B)
    (hA : 2 * d1 ≤ A) (hB : 2 * d2 ≤ B) : ¬ IsPrime P := by
  rcases hd1 with ⟨f1, hf1⟩
  rcases hd2 with ⟨f2, hf2⟩
  have hprod : P = f1 * f2 := by
    have h1 : D * P = D * (f1 * f2) := by
      rw [hkey, hf1, hf2]
      calc (d1 * f1) * (d2 * f2)
          = (d1 * d2) * (f1 * f2) := by
              rw [Nat.mul_assoc, Nat.mul_left_comm f1 d2 f2, ← Nat.mul_assoc]
        _ = D * (f1 * f2) := by rw [hD]
    exact Nat.eq_of_mul_eq_mul_left hDpos h1
  rw [hprod]
  have hd1pos : 0 < d1 := by
    cases d1 with
    | zero => rw [Nat.zero_mul] at hD; omega
    | succ _ => omega
  have hd2pos : 0 < d2 := by
    cases d2 with
    | zero => rw [Nat.mul_zero] at hD; omega
    | succ _ => omega
  have hf1_ge : 2 ≤ f1 := by
    match Nat.lt_or_ge f1 2 with
    | Or.inr hge => exact hge
    | Or.inl hlt =>
      have h1 : f1 ≤ 1 := by omega
      have h2 : d1 * f1 ≤ d1 * 1 := Nat.mul_le_mul_left d1 h1
      omega
  have hf2_ge : 2 ≤ f2 := by
    match Nat.lt_or_ge f2 2 with
    | Or.inr hge => exact hge
    | Or.inl hlt =>
      have h1 : f2 ≤ 1 := by omega
      have h2 : d2 * f2 ≤ d2 * 1 := Nat.mul_le_mul_left d2 h1
      omega
  exact not_isPrime_of_mul hf1_ge hf2_ge

-- ============================================================================
-- 1. Counterexample #1 (Smallest 6-digit witness): n = 104040
--    10 * 104040 = 1020^2,  1020^2 = 999999 + 201^2
-- ============================================================================

theorem key_identity_104040 (r : Nat) (hr : 1 ≤ r) :
    999999 * primeCandidate 104040 6 r =
      (1020 * 1000 ^ r - 201) * (1020 * 1000 ^ r + 201) := by
  have h1000 := pow1000_ge_1000 hr
  have hM : (10 ^ 6 : Nat) = 1000 * 1000 := rfl
  have hMsub : (10 ^ 6 : Nat) - 1 = 999999 := rfl
  have h := general_diff_sq_factor 104040 1020 201 1000 (10 ^ 6) r
    hM (by change 1 ≤ 1000000; omega) rfl (by rw [hMsub]) (by omega)
  rw [hMsub] at h
  exact h

theorem not_prime_104040 (r : Nat) (hr : 1 ≤ r) :
    ¬ IsPrime (primeCandidate 104040 6 r) := by
  have hkey := key_identity_104040 r hr
  have h1000 := pow1000_ge_1000 hr
  by_cases heven : r % 2 = 0
  · let k := r / 2
    have hr_eq : r = 2 * k := by omega
    have hmod999 : 1000 ^ r % 999999 = 1 := by
      rw [hr_eq]; exact pow1000_2k_mod_999999 k
    have hmod819 : 1000 ^ r % 819 = 1 :=
      mod_of_mul_mod (d := 819) (q := 1221) hmod999
    have hmod1221 : 1000 ^ r % 1221 = 1 :=
      mod_of_mul_mod (d := 1221) (q := 819) hmod999
    have hd1 : 819 ∣ 1020 * 1000 ^ r - 201 := by
      apply dvd_sub_of_mod_eq (by omega)
      rw [Nat.mul_mod, hmod819]
    have hd2 : 1221 ∣ 1020 * 1000 ^ r + 201 := by
      apply Nat.dvd_of_mod_eq_zero
      rw [Nat.add_mod, Nat.mul_mod, hmod1221]
    exact not_prime_from_split (by omega) rfl hkey hd1 hd2 (by omega) (by omega)
  · let k := r / 2
    have hr_eq : r = 2 * k + 1 := by omega
    have hpow_split : 1000 ^ r = 1000 ^ (2 * k) * 1000 := by
      rw [hr_eq, Nat.pow_succ]
    have hmod999 : 1000 ^ (2 * k) % 999999 = 1 := pow1000_2k_mod_999999 k
    have hmod99 : 1000 ^ r % 99 = 10 := by
      rw [hpow_split, Nat.mul_mod, mod_of_mul_mod (d := 99) (q := 10101) hmod999]
    have hmod10101 : 1000 ^ r % 10101 = 1000 := by
      rw [hpow_split, Nat.mul_mod, mod_of_mul_mod (d := 10101) (q := 99) hmod999]
    have hd1 : 99 ∣ 1020 * 1000 ^ r - 201 := by
      apply dvd_sub_of_mod_eq (by omega)
      rw [Nat.mul_mod, hmod99]
    have hd2 : 10101 ∣ 1020 * 1000 ^ r + 201 := by
      apply Nat.dvd_of_mod_eq_zero
      rw [Nat.add_mod, Nat.mul_mod, hmod10101]
    exact not_prime_from_split (by omega) rfl hkey hd1 hd2 (by omega) (by omega)

theorem ne_pow10_104040 (m : Nat) : 104040 ≠ 10 ^ m := by
  by_cases h : m ≤ 5
  · have hle : 10 ^ m ≤ 10 ^ 5 := Nat.pow_le_pow_right (by omega : 0 < 10) h
    have h5 : 10 ^ 5 = 100000 := rfl
    omega
  · have hge : 10 ^ 6 ≤ 10 ^ m := Nat.pow_le_pow_right (by omega : 0 < 10) (by omega)
    have h6 : 10 ^ 6 = 1000000 := rfl
    omega

-- ============================================================================
-- 2. Counterexample #2 (Independent second witness): n = 190440
--    10 * 190440 = 1380^2,  1380^2 = 999999 + 951^2
-- ============================================================================

theorem key_identity_190440 (r : Nat) (hr : 1 ≤ r) :
    999999 * primeCandidate 190440 6 r =
      (1380 * 1000 ^ r - 951) * (1380 * 1000 ^ r + 951) := by
  have h1000 := pow1000_ge_1000 hr
  have hM : (10 ^ 6 : Nat) = 1000 * 1000 := rfl
  have hMsub : (10 ^ 6 : Nat) - 1 = 999999 := rfl
  have h := general_diff_sq_factor 190440 1380 951 1000 (10 ^ 6) r
    hM (by change 1 ≤ 1000000; omega) rfl (by rw [hMsub]) (by omega)
  rw [hMsub] at h
  exact h

theorem not_prime_190440 (r : Nat) (hr : 1 ≤ r) :
    ¬ IsPrime (primeCandidate 190440 6 r) := by
  have hkey := key_identity_190440 r hr
  have h1000 := pow1000_ge_1000 hr
  by_cases heven : r % 2 = 0
  · let k := r / 2
    have hr_eq : r = 2 * k := by omega
    have hmod999 : 1000 ^ r % 999999 = 1 := by
      rw [hr_eq]; exact pow1000_2k_mod_999999 k
    have hmod429 : 1000 ^ r % 429 = 1 :=
      mod_of_mul_mod (d := 429) (q := 2331) hmod999
    have hmod2331 : 1000 ^ r % 2331 = 1 :=
      mod_of_mul_mod (d := 2331) (q := 429) hmod999
    have hd1 : 429 ∣ 1380 * 1000 ^ r - 951 := by
      apply dvd_sub_of_mod_eq (by omega)
      rw [Nat.mul_mod, hmod429]
    have hd2 : 2331 ∣ 1380 * 1000 ^ r + 951 := by
      apply Nat.dvd_of_mod_eq_zero
      rw [Nat.add_mod, Nat.mul_mod, hmod2331]
    exact not_prime_from_split (by omega) rfl hkey hd1 hd2 (by omega) (by omega)
  · let k := r / 2
    have hr_eq : r = 2 * k + 1 := by omega
    have hpow_split : 1000 ^ r = 1000 ^ (2 * k) * 1000 := by
      rw [hr_eq, Nat.pow_succ]
    have hmod999 : 1000 ^ (2 * k) % 999999 = 1 := pow1000_2k_mod_999999 k
    have hmod21 : 1000 ^ r % 21 = 13 := by
      rw [hpow_split, Nat.mul_mod, mod_of_mul_mod (d := 21) (q := 47619) hmod999]
    have hmod47619 : 1000 ^ r % 47619 = 1000 := by
      rw [hpow_split, Nat.mul_mod, mod_of_mul_mod (d := 47619) (q := 21) hmod999]
    have hd1 : 21 ∣ 1380 * 1000 ^ r - 951 := by
      apply dvd_sub_of_mod_eq (by omega)
      rw [Nat.mul_mod, hmod21]
    have hd2 : 47619 ∣ 1380 * 1000 ^ r + 951 := by
      apply Nat.dvd_of_mod_eq_zero
      rw [Nat.add_mod, Nat.mul_mod, hmod47619]
    exact not_prime_from_split (by omega) rfl hkey hd1 hd2 (by omega) (by omega)

theorem ne_pow10_190440 (m : Nat) : 190440 ≠ 10 ^ m := by
  by_cases h : m ≤ 5
  · have hle : 10 ^ m ≤ 10 ^ 5 := Nat.pow_le_pow_right (by omega : 0 < 10) h
    have h5 : 10 ^ 5 = 100000 := rfl
    omega
  · have hge : 10 ^ 6 ≤ 10 ^ m := Nat.pow_le_pow_right (by omega : 0 < 10) (by omega)
    have h6 : 10 ^ 6 = 1000000 := rfl
    omega

-- ============================================================================
-- 3. Main Theorems: Formal Refutation of OeisA86766.conjecture2
-- ============================================================================

/-- Formal refutation of `OeisA86766.conjecture2` via smallest 6-digit witness `n = 104040`. -/
theorem disproof_OeisA86766_conjecture2 :
    ¬ (∀ n d : Nat, 0 < n → HasDigits10 n d → (∀ m : Nat, n ≠ 10 ^ m) →
        ∃ r : Nat, 0 < r ∧ IsPrime (primeCandidate n d r)) := by
  intro hconj
  rcases hconj 104040 6 (by omega) hasDigits10_104040 ne_pow10_104040 with ⟨r, hr, hp⟩
  exact not_prime_104040 r hr hp

/-- Independent second witness refutation via `n = 190440`. -/
theorem disproof_OeisA86766_conjecture2_witness_190440 :
    ¬ (∀ n d : Nat, 0 < n → HasDigits10 n d → (∀ m : Nat, n ≠ 10 ^ m) →
        ∃ r : Nat, 0 < r ∧ IsPrime (primeCandidate n d r)) := by
  intro hconj
  rcases hconj 190440 6 (by omega) hasDigits10_190440 ne_pow10_190440 with ⟨r, hr, hp⟩
  exact not_prime_190440 r hr hp

#print axioms disproof_OeisA86766_conjecture2
#print axioms disproof_OeisA86766_conjecture2_witness_190440

end OeisA86766PureInit
