module

public import Mathlib.Data.Nat.Digits.Defs
public import Mathlib.Data.Nat.Digits.Lemmas
public import Mathlib.Data.Nat.Log
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Order.Lattice.Nat
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
# Kernel-Verified Disproof of `OeisA86766.conjecture2`

Upstream target:
  `FormalConjectures/OEIS/86766.lean:163` (`formal-conjectures@9097e2f90e66d2f6244209cb1c07f7120d17ec53`)
  `theorem OeisA86766.conjecture2 (n : ℕ) (hn : 0 < n) (h : ∀ m : ℕ, n ≠ 10 ^ m) : a n ≠ 0`

Inlined byte-exact definition of `OeisA86766.a` from `FormalConjectures/OEIS/86766.lean:38-45`
using Lean 4.33.1 `module` + targeted `public import Mathlib.*`.

Refutation via explicit 6-digit witness `n = 104040` (smallest of 7 witnesses from the
difference-of-squares algebraic family `u^2 - v^2 = 10^6 - 1 = 999999` with `10 ∣ u`):
  * `10 * 104040 = 1040400 = 1020^2`, `1020^2 - 201^2 = 999999 = 10^6 - 1`.
  * For EVERY `r ≥ 1`:
      `999999 * primeCandidate(104040, r) = (1020 * 1000^r - 201) * (1020 * 1000^r + 201)`.
  * Parity split into two factors `≥ 101`:
      - `r` even: `819 ∣ (1020 * 1000^r - 201)` and `1221 ∣ (1020 * 1000^r + 201)`, `819 * 1221 = 999999`.
      - `r` odd : ` 99 ∣ (1020 * 1000^r - 201)` and `10101 ∣ (1020 * 1000^r + 201)`, `99 * 10101 = 999999`.
  * Therefore `primeCandidate(104040, r)` is composite for every `r ≥ 1`, hence `OeisA86766.a 104040 = sInf ∅ = 0`,
    while `0 < 104040` and `∀ m : ℕ, 104040 ≠ 10 ^ m`.

Zero placeholders, zero compiler-trusted evaluation, standard Lean axioms only.
-/

@[expose] public section

namespace OeisA86766

/-- Sequence $a(n)$ is the smallest $r > 0$ such that the concatenation of $n$, $r$ times
with itself, multiplied by $10$ plus $1$, is prime, or $0$ if no such prime exists.
(Byte-exact verbatim definition from `FormalConjectures/OEIS/86766.lean:38-45`.) -/
noncomputable def a (n : ℕ) : ℕ :=
  if n = 0 then 0
  else
    let ℓ : ℕ := (Nat.digits 10 n).length
    let M : ℕ := 10 ^ ℓ
    let repCatVal (r : ℕ) : ℕ := n * ∑ i ∈ Finset.range r, M ^ i
    let primeCandidate (r : ℕ) : ℕ := repCatVal r * 10 + 1
    sInf {r : ℕ | 0 < r ∧ (primeCandidate r).Prime}

end OeisA86766

namespace OeisA86766Disproof

private theorem geom_sum_mul (M r : ℕ) (hM : 1 ≤ M) :
    (M - 1) * (∑ i ∈ Finset.range r, M ^ i) + 1 = M ^ r := by
  induction r with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, Nat.mul_add, Nat.pow_succ]
    have hstep : (M - 1) * M ^ k + M ^ k = M ^ k * M := by
      have h1 : (M - 1 + 1) * M ^ k = M * M ^ k := by
        have : M - 1 + 1 = M := by omega
        rw [this]
      rw [Nat.add_mul, Nat.one_mul] at h1
      rw [h1, Nat.mul_comm]
    omega

private theorem diff_sq_add {a b : ℕ} (h : b ≤ a) :
    (a - b) * (a + b) + b * b = a * a := by
  have h1 : a - b + b = a := Nat.sub_add_cancel h
  have h2 : (a - b) * (a + b) + b * (a + b) = a * (a + b) := by
    rw [← Nat.add_mul, h1]
  have hba : b * (a + b) = b * a + b * b := Nat.mul_add b a b
  have hab : a * (a + b) = a * a + a * b := Nat.mul_add a a b
  rw [hba, hab] at h2
  have hcomm : b * a = a * b := Nat.mul_comm b a
  omega

private theorem pow1000_2k_mod_999999 (k : ℕ) : 1000 ^ (2 * k) % 999999 = 1 := by
  induction k with
  | zero => rfl
  | succ m ih =>
    have hpow : 1000 ^ (2 * (m + 1)) = 1000 ^ (2 * m) * 1000 ^ 2 := by
      rw [Nat.mul_add, Nat.mul_one, Nat.pow_add]
    rw [hpow, Nat.mul_mod, ih]
    norm_num

private theorem pow1000_ge_1000 {r : ℕ} (hr : 1 ≤ r) : 1000 ≤ 1000 ^ r := by
  have h : 1000 ^ 1 ≤ 1000 ^ r := Nat.pow_le_pow_right (by omega : 0 < 1000) hr
  simpa using h

private theorem dvd_sub_of_mod_eq {a b d : ℕ} (hge : b ≤ a) (hmod : a % d = b % d) : d ∣ a - b := by
  have h1 : a = d * (a / d) + a % d := (Nat.div_add_mod a d).symm
  have h2 : b = d * (b / d) + b % d := (Nat.div_add_mod b d).symm
  have hdiv : b / d ≤ a / d := Nat.div_le_div_right hge
  refine ⟨a / d - b / d, ?_⟩
  rw [Nat.mul_sub]
  omega

private theorem mod_of_mul_mod {x d q c : ℕ} (h : x % (d * q) = c) : x % d = c % d := by
  have hm := Nat.mod_mul_right_mod x d q
  rw [h] at hm
  exact hm.symm

private theorem not_prime_of_mul {a b : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b) : ¬ (a * b).Prime := by
  intro hp
  have hdvd : a ∣ a * b := ⟨b, rfl⟩
  cases hp.eq_one_or_self_of_dvd a hdvd with
  | inl h1 => omega
  | inr hab =>
    have hge : a * 2 ≤ a * b := Nat.mul_le_mul_left a hb
    omega

private theorem not_prime_from_split {P A B D d1 d2 : ℕ}
    (hDpos : 0 < D) (hD : d1 * d2 = D) (hkey : D * P = A * B)
    (hd1 : d1 ∣ A) (hd2 : d2 ∣ B)
    (hA : 2 * d1 ≤ A) (hB : 2 * d2 ≤ B) : ¬ P.Prime := by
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
  exact not_prime_of_mul hf1_ge hf2_ge

private theorem key_identity_104040 (r : ℕ) (hr : 1 ≤ r) :
    999999 * ((104040 * ∑ i ∈ Finset.range r, (10 ^ 6) ^ i) * 10 + 1) =
      (1020 * 1000 ^ r - 201) * (1020 * 1000 ^ r + 201) := by
  have h1000 := pow1000_ge_1000 hr
  have hg := geom_sum_mul (10 ^ 6) r (by norm_num)
  have hMsub : (10 ^ 6 : ℕ) - 1 = 999999 := by norm_num
  rw [hMsub] at hg
  have hds := diff_sq_add (a := 1020 * 1000 ^ r) (b := 201) (by omega)
  have hKr_sq : 1000 ^ r * 1000 ^ r = (10 ^ 6) ^ r := by
    have hM : (10 ^ 6 : ℕ) = 1000 * 1000 := by norm_num
    rw [hM, Nat.mul_pow]
  have hsq : (1020 * 1000 ^ r) * (1020 * 1000 ^ r) = 1040400 * (10 ^ 6) ^ r := by
    calc (1020 * 1000 ^ r) * (1020 * 1000 ^ r)
        = (1020 * 1020) * (1000 ^ r * 1000 ^ r) := by
            rw [Nat.mul_assoc, Nat.mul_left_comm (1000 ^ r) 1020 (1000 ^ r), ← Nat.mul_assoc]
      _ = 1040400 * (10 ^ 6) ^ r := by rw [hKr_sq]
  have h201 : 201 * 201 = 40401 := by norm_num
  rw [hsq, h201] at hds
  have hrearr :
      999999 * ((104040 * ∑ i ∈ Finset.range r, (10 ^ 6) ^ i) * 10 + 1) =
      1040400 * (999999 * ∑ i ∈ Finset.range r, (10 ^ 6) ^ i) + 999999 := by
    ring
  have hmul : 1040400 * (999999 * ∑ i ∈ Finset.range r, (10 ^ 6) ^ i) + 1040400 =
      1040400 * (10 ^ 6) ^ r := by
    have h := congrArg (1040400 * ·) hg
    rw [Nat.mul_add, Nat.mul_one] at h
    exact h
  omega

private theorem not_prime_104040 (r : ℕ) (hr : 1 ≤ r) :
    ¬ ((104040 * ∑ i ∈ Finset.range r, (10 ^ 6) ^ i) * 10 + 1).Prime := by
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
    exact not_prime_from_split (by omega) (by norm_num) hkey hd1 hd2 (by omega) (by omega)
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
    exact not_prime_from_split (by omega) (by norm_num) hkey hd1 hd2 (by omega) (by omega)

private theorem digits_len_104040 : (Nat.digits 10 104040).length = 6 := by decide

private theorem a_104040_eq_zero : OeisA86766.a 104040 = 0 := by
  unfold OeisA86766.a
  simp only [show (104040 : ℕ) ≠ 0 by omega, ↓reduceIte, digits_len_104040]
  have hempty :
      {r : ℕ | 0 < r ∧ ((104040 * ∑ i ∈ Finset.range r, (10 ^ 6) ^ i) * 10 + 1).Prime} = ∅ := by
    ext r
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
    intro hr
    exact not_prime_104040 r hr
  rw [hempty, Nat.sInf_empty]

private theorem ne_pow10_104040 (m : ℕ) : (104040 : ℕ) ≠ 10 ^ m := by
  by_cases h : m ≤ 5
  · have hle : 10 ^ m ≤ 10 ^ 5 := Nat.pow_le_pow_right (by omega : 0 < 10) h
    have h5 : (10 ^ 5 : ℕ) = 100000 := by norm_num
    omega
  · have hge : 10 ^ 6 ≤ 10 ^ m := Nat.pow_le_pow_right (by omega : 0 < 10) (by omega)
    have h6 : (10 ^ 6 : ℕ) = 1000000 := by norm_num
    omega

end OeisA86766Disproof

/-- Refutation of `OeisA86766.conjecture2` (Farideh Firoozbakht, Jan 07 2015). -/
theorem OeisA86766.conjecture2_disproof :
    ¬ (∀ (n : ℕ), 0 < n → (∀ m : ℕ, n ≠ 10 ^ m) → OeisA86766.a n ≠ 0) := by
  intro hconj
  exact hconj 104040 (by omega) OeisA86766Disproof.ne_pow10_104040 OeisA86766Disproof.a_104040_eq_zero

#print axioms OeisA86766.conjecture2_disproof
