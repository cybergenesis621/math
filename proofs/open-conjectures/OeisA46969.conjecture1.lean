module

public import Mathlib.NumberTheory.Bernoulli
public import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Positivity

/-!
# Complete Kernel-Verified Proof of `OeisA46969.conjecture1`

Inlined byte-exact definition from `FormalConjectures/OEIS/46969.lean` (upstream commit
`9097e2f90e66d2f6244209cb1c07f7120d17ec53`) using standalone Mathlib imports.

Exact target:
  `theorem OeisA46969.conjecture1 (p : ℕ) (hp : p.Prime) (hp' : (2 * p - 1).Prime) (h3 : 3 < p) : (OeisA46969.a p / 12).Prime`

Proof outline (100% elementary, zero placeholders, zero compiler-trusted evaluation):
1. `p % 3 = 1`, so by `Bernoulli.vonStaudt_clausen p`, the only primes `r` with `(r - 1) ∣ 2p`
   are `{2, 3}`, yielding `bernoulli (2 * p) = (6 * I - 5 : ℤ) / 6` for some `I : ℤ`.
2. **Adams' divisibility `p ∣ (6 * I - 5)`** via the multiplication-by-2 bijection on `{1..p-1}`
   mod `p^2` (giving `p^2 ∣ ∑_{v=1}^{p-1} v^{2p}`) combined with Faulhaber's `sum_range_pow`.
3. **Kummer non-divisibility `(2p - 1) ∤ (6 * I - 5)`** via the multiplication-by-2 bijection on
   `{1..q-1}` mod `q^2` (`q = 2p - 1`, giving `(2^{q+1} - 1) ∑_{v=1}^{q-1} v^{q+1} ≡ q ((q-1)/2)^2 [MOD q^2]`)
   combined with Faulhaber's `sum_range_pow`.
4. Writing `6 * I - 5 = p * M`, `M` is coprime to `12 * (2 * p - 1)`, so
   `a p = (bernoulli (2 * p) / (2 * p * (2 * p - 1))).den = 12 * (2 * p - 1)`,
   hence `a p / 12 = 2 * p - 1`, which is prime by `hp'`.
-/

@[expose] public section

namespace OeisA46969

/-- Denominators of coefficients in Stirling's expansion for $\log(\Gamma(z))$. -/
def a (n : ℕ) : ℕ :=
  if n = 0 then 0
  else
    let m := 2 * n
    let k := m * (m - 1)
    (bernoulli m / (k : ℚ)).den

end OeisA46969

namespace OeisA46969Proof

open scoped BigOperators
open Finset

private lemma p_mod_three_eq_one {p : ℕ} (hp : p.Prime) (hp' : (2 * p - 1).Prime) (h3 : 3 < p) :
    p % 3 = 1 := by
  have hmod : p % 3 = 0 ∨ p % 3 = 1 ∨ p % 3 = 2 := by omega
  rcases hmod with h0 | h1 | h2
  · have h3dvd : 3 ∣ p := Nat.dvd_of_mod_eq_zero h0
    rcases (Nat.dvd_prime hp).mp h3dvd with h | h <;> omega
  · exact h1
  · have h3dvd : 3 ∣ (2 * p - 1) := by omega
    rcases (Nat.dvd_prime hp').mp h3dvd with h | h <;> omega

private lemma vonStaudt_two_mul_prime {p : ℕ} (hp : p.Prime) (hp' : (2 * p - 1).Prime) (h3 : 3 < p) :
    ∃ I : ℤ, bernoulli (2 * p) = ((6 * I - 5 : ℤ) : ℚ) / 6 := by
  have hp3 : p % 3 = 1 := p_mod_three_eq_one hp hp' h3
  have hset :
      (Finset.range (2 * p + 2)).filter (fun r => r.Prime ∧ (r - 1) ∣ 2 * p) = {2, 3} := by
    ext r
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨_, hr_prime, hr_dvd⟩
      have hr1_pos : 0 < r - 1 := Nat.sub_pos_of_lt hr_prime.one_lt
      have hdiv_cases : r - 1 = 1 ∨ r - 1 = 2 ∨ r - 1 = p ∨ r - 1 = 2 * p := by
        rcases (Nat.dvd_mul).mp hr_dvd with ⟨a, b, ha, hb, hab⟩
        have ha_c : a = 1 ∨ a = 2 := (Nat.dvd_prime Nat.prime_two).mp ha
        have hb_c : b = 1 ∨ b = p := (Nat.dvd_prime hp).mp hb
        rcases ha_c with rfl | rfl <;> rcases hb_c with rfl | rfl <;> omega
      rcases hdiv_cases with h | h | h | h
      · left; omega
      · right; omega
      · exfalso
        have hr_eq : r = p + 1 := by omega
        have hp_odd : p % 2 = 1 := by
          rcases Nat.Prime.eq_two_or_odd hp with rfl | hodd
          · omega
          · exact hodd
        have h2dvd : 2 ∣ r := by omega
        rcases (Nat.dvd_prime hr_prime).mp h2dvd with h' | h' <;> omega
      · exfalso
        have hr_eq : r = 2 * p + 1 := by omega
        have h3dvd : 3 ∣ r := by omega
        rcases (Nat.dvd_prime hr_prime).mp h3dvd with h' | h' <;> omega
    · rintro (rfl | rfl)
      · exact ⟨by omega, Nat.prime_two, one_dvd _⟩
      · exact ⟨by omega, Nat.prime_three, dvd_mul_right 2 p⟩
  have hvsc := Bernoulli.vonStaudt_clausen p
  rw [hset] at hvsc
  rcases hvsc with ⟨I, hI⟩
  refine ⟨I, ?_⟩
  simp only [Finset.sum_pair (by decide : (2 : ℕ) ≠ 3), Nat.cast_ofNat] at hI
  push_cast
  linarith

private lemma rat_div_den_dvd (a : ℤ) (b : ℕ) : ((a : ℚ) / (b : ℚ)).den ∣ b := by
  have h : (a : ℚ) / (b : ℚ) = Rat.divInt a (b : ℤ) := by
    rw [Rat.divInt_eq_div]; push_cast; rfl
  rw [h]
  exact Int.natCast_dvd_natCast.mp (Rat.den_dvd a (b : ℤ))

/-- For every `i : ℕ` and every prime `q`, `q ∤ (q * bernoulli i).den` (from von Staudt-Clausen). -/
private lemma not_dvd_den_mul_bernoulli (q : ℕ) [Fact q.Prime] (i : ℕ) :
    ¬ q ∣ ((q : ℚ) * bernoulli i).den := by
  have hq : q.Prime := Fact.out
  rcases i with _ | _ | i
  · simp [bernoulli_zero, hq.ne_one]
  · rw [bernoulli_one]
    rcases eq_or_ne q 2 with rfl | hq2
    · norm_num
    · intro hdvd
      have hval : (q : ℚ) * (-1 / 2) = ((-(q : ℤ) : ℤ) : ℚ) / ((2 : ℕ) : ℚ) := by
        push_cast; ring
      have hden_dvd : ((q : ℚ) * (-1 / 2)).den ∣ 2 := by
        rw [hval]; exact rat_div_den_dvd (-(q : ℤ)) 2
      have hq_dvd_2 : q ∣ 2 := dvd_trans hdvd hden_dvd
      rcases (Nat.dvd_prime Nat.prime_two).mp hq_dvd_2 with h | h
      · exact hq.ne_one h
      · exact hq2 h
  · rcases Nat.even_or_odd (i + 2) with ⟨k, hk⟩ | hodd
    · have hk2 : i + 2 = 2 * k := by omega
      rw [hk2]
      obtain ⟨I, hI⟩ := Bernoulli.vonStaudt_clausen k
      set S := (Finset.range (2 * k + 2)).filter (fun r => r.Prime ∧ (r - 1) ∣ 2 * k)
      have hB : bernoulli (2 * k) = (I : ℚ) - ∑ r ∈ S, (1 : ℚ) / r := by linarith
      rw [hB, mul_sub, Finset.mul_sum]
      have hterm : ∀ r ∈ S, ¬ q ∣ ((q : ℚ) * ((1 : ℚ) / r)).den := by
        intro r hr
        have hrp : r.Prime := (Finset.mem_filter.mp hr).2.1
        by_cases hrq : r = q
        · rw [hrq]
          have hqne : (q : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne_zero
          rw [show (q : ℚ) * (1 / (q : ℚ)) = 1 by field_simp [hqne]]
          simp [hq.ne_one]
        · have hden_dvd : ((q : ℚ) * ((1 : ℚ) / r)).den ∣ r := by
            rw [show (q : ℚ) * ((1 : ℚ) / r) = ((q : ℤ) : ℚ) / (r : ℚ) by push_cast; ring]
            exact rat_div_den_dvd (q : ℤ) r
          intro hq_dvd
          have hqr : q ∣ r := dvd_trans hq_dvd hden_dvd
          rcases (Nat.dvd_prime hrp).mp hqr with h | h
          · exact hq.ne_one h
          · exact hrq h.symm
      have hsum_cop : (∑ r ∈ S, (q : ℚ) * ((1 : ℚ) / r)).den.Coprime q := by
        refine Nat.Coprime.of_dvd_left (Rat.den_sum_dvd_prod_den _ _) ?_
        refine Nat.Coprime.prod_left fun r hr => ?_
        exact ((Nat.Prime.coprime_iff_not_dvd hq).mpr (hterm r hr)).symm
      have hint_cop : ((q : ℚ) * (I : ℚ)).den.Coprime q := by
        have h1 : ((q : ℚ) * (I : ℚ)).den = 1 := by
          refine Nat.dvd_one.mp ?_
          rw [show (q : ℚ) * (I : ℚ) = (((q : ℤ) * I : ℤ) : ℚ) / ((1 : ℕ) : ℚ) by push_cast; ring]
          exact rat_div_den_dvd ((q : ℤ) * I) 1
        rw [h1]; exact Nat.coprime_one_left q
      have hsub_cop : ((q : ℚ) * (I : ℚ) - ∑ r ∈ S, (q : ℚ) * ((1 : ℚ) / r)).den.Coprime q := by
        rw [sub_eq_add_neg]
        refine Nat.Coprime.of_dvd_left (Rat.add_den_dvd _ _) ?_
        rw [Rat.neg_den]
        exact hint_cop.mul_left hsum_cop
      exact (Nat.Prime.coprime_iff_not_dvd hq).mp hsub_cop.symm
    · rw [bernoulli_eq_zero_of_odd hodd (by omega), mul_zero]
      simp [hq.ne_one]

/-- Every Faulhaber remainder term `i < m` for `m` even (`m ≥ 4`) and prime `q ∤ (m + 1)`
    has `q ^ 2` dividing it `q`-adically (i.e., `term / q^2` has `q ∤ den`). -/
private lemma faulhaber_rem_div_q_sq_pIntegral (q m : ℕ) [Fact q.Prime]
    (hm_even : Even m) (hm4 : 4 ≤ m) (hq_cop : ¬ q ∣ (m + 1)) :
    ¬ q ∣ ((∑ i ∈ Finset.range m,
      bernoulli i * ((m + 1).choose i : ℚ) * (q : ℚ) ^ (m + 1 - i) / (m + 1 : ℚ)) / (q : ℚ) ^ 2).den := by
  have hq : q.Prime := Fact.out
  have hq_ne : (q : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne_zero
  rw [Finset.sum_div]
  have hcop_all : (∑ i ∈ Finset.range m,
      bernoulli i * ((m + 1).choose i : ℚ) * (q : ℚ) ^ (m + 1 - i) / (m + 1 : ℚ) / (q : ℚ) ^ 2).den.Coprime q := by
    refine Nat.Coprime.of_dvd_left (Rat.den_sum_dvd_prod_den _ _) ?_
    refine Nat.Coprime.prod_left fun i hi => ?_
    have him : i < m := Finset.mem_range.mp hi
    by_cases hi_last : i = m - 1
    · have hi_odd : Odd i := by
        rcases hm_even with ⟨t, rfl⟩
        exact ⟨t - 1, by omega⟩
      have hi_gt1 : 1 < i := by omega
      rw [bernoulli_eq_zero_of_odd hi_odd hi_gt1]
      simp
    · have hexp : 3 ≤ m + 1 - i := by omega
      have hrew :
          bernoulli i * ((m + 1).choose i : ℚ) * (q : ℚ) ^ (m + 1 - i) / (m + 1 : ℚ) / (q : ℚ) ^ 2 =
          ((q : ℚ) * bernoulli i) * ((((m + 1).choose i * q ^ (m + 1 - i - 3) : ℕ) : ℚ) / ((m + 1 : ℕ) : ℚ)) := by
        have hpow : (q : ℚ) ^ (m + 1 - i) = (q : ℚ) ^ 3 * (q : ℚ) ^ (m + 1 - i - 3) := by
          rw [← pow_add, show 3 + (m + 1 - i - 3) = m + 1 - i by omega]
        rw [hpow]
        push_cast
        field_simp [hq_ne]
      rw [hrew]
      have hc1 : ((q : ℚ) * bernoulli i).den.Coprime q :=
        ((Nat.Prime.coprime_iff_not_dvd hq).mpr (not_dvd_den_mul_bernoulli q i)).symm
      have hc2 : ((((m + 1).choose i * q ^ (m + 1 - i - 3) : ℕ) : ℚ) / ((m + 1 : ℕ) : ℚ)).den.Coprime q := by
        have hdvd : ((((m + 1).choose i * q ^ (m + 1 - i - 3) : ℕ) : ℚ) / ((m + 1 : ℕ) : ℚ)).den ∣ (m + 1) := by
          rw [show ((((m + 1).choose i * q ^ (m + 1 - i - 3) : ℕ) : ℚ) / ((m + 1 : ℕ) : ℚ)) =
            ((((m + 1).choose i * q ^ (m + 1 - i - 3) : ℕ) : ℤ) : ℚ) / ((m + 1 : ℕ) : ℚ) by push_cast; rfl]
          exact rat_div_den_dvd _ (m + 1)
        exact Nat.Coprime.of_dvd_left hdvd (((Nat.Prime.coprime_iff_not_dvd hq).mpr hq_cop).symm)
      exact Nat.Coprime.of_dvd_left (Rat.mul_den_dvd _ _) (hc1.mul_left hc2)
  exact (Nat.Prime.coprime_iff_not_dvd hq).mp hcop_all.symm

/-- Elementary congruence: `(r + k * p) ^ p ≡ r ^ p [MOD p ^ 2]` for any `p, r, k`. -/
private lemma pow_prime_add_mul_modEq (p r k : ℕ) :
    (r + k * p) ^ p ≡ r ^ p [MOD p ^ 2] := by
  rw [add_pow, Nat.ModEq]
  have hsum :
      (∑ j ∈ Finset.range (p + 1), r ^ j * (k * p) ^ (p - j) * p.choose j) % p ^ 2 =
      (r ^ p) % p ^ 2 := by
    rw [Finset.sum_range_succ, Nat.sub_self, pow_zero, mul_one, Nat.choose_self, mul_one]
    have hrest : p ^ 2 ∣ ∑ j ∈ Finset.range p, r ^ j * (k * p) ^ (p - j) * p.choose j := by
      refine Finset.dvd_sum fun j hj => ?_
      have hjp : j < p := Finset.mem_range.mp hj
      by_cases hj1 : j = p - 1
      · have hsub : p - j = 1 := by omega
        rw [hsub, pow_one, show p.choose j = p by rw [hj1, Nat.choose_symm_of_eq_add (by omega : p = (p - 1) + 1), Nat.choose_one_right]]
        refine ⟨r ^ j * k, ?_⟩; ring
      · have hsub : 2 ≤ p - j := by omega
        have hp2 : p ^ 2 ∣ (k * p) ^ (p - j) := by
          rw [mul_pow]
          exact dvd_mul_of_dvd_right (pow_dvd_pow p hsub) _
        exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hp2 _) _
    rcases hrest with ⟨t, ht⟩
    rw [ht, Nat.mul_add_mod]
  exact hsum

private lemma modEq_sum {ι : Type*} [DecidableEq ι] (s : Finset ι) (f g : ι → ℕ) (m : ℕ)
    (h : ∀ i ∈ s, f i ≡ g i [MOD m]) :
    ∑ i ∈ s, f i ≡ ∑ i ∈ s, g i [MOD m] := by
  induction s using Finset.induction_on with
  | empty => simp [Nat.ModEq]
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a s)).add (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

/-- Elementary congruence: `(r + k * q) ^ (q + 1) ≡ r ^ (q + 1) + k * q * r [MOD q ^ 2]`
    for prime `q`! -/
private lemma pow_prime_succ_add_mul_modEq (q r k : ℕ) (hq : q.Prime) :
    (r + k * q) ^ (q + 1) ≡ r ^ (q + 1) + k * q * r [MOD q ^ 2] := by
  have : Fact q.Prime := ⟨hq⟩
  have h1 : (r + k * q) ^ (q + 1) = (r + k * q) ^ q * (r + k * q) := pow_succ _ _
  have h2 : (r + k * q) ^ q ≡ r ^ q [MOD q ^ 2] := pow_prime_add_mul_modEq q r k
  have h3 : (r + k * q) ^ (q + 1) ≡ r ^ q * (r + k * q) [MOD q ^ 2] := by
    rw [h1]
    exact h2.mul_right (r + k * q)
  have hflt : r ^ q ≡ r [MOD q] := by
    rw [← ZMod.natCast_eq_natCast_iff]
    simp [ZMod.pow_card]
  have hmul_q : r ^ q * (k * q) ≡ r * (k * q) [MOD q ^ 2] := by
    have hq_mul : q * r ^ q ≡ q * r [MOD q * q] := Nat.ModEq.mul_left' q hflt
    have hqk : (q * r ^ q) * k ≡ (q * r) * k [MOD q * q] := hq_mul.mul_right k
    simpa [pow_two, mul_comm, mul_left_comm, mul_assoc] using hqk
  have h4 : r ^ q * (r + k * q) ≡ r ^ (q + 1) + k * q * r [MOD q ^ 2] := by
    rw [mul_add, ← pow_succ]
    have hadd := (Nat.ModEq.refl (r ^ (q + 1))).add hmul_q
    simpa [mul_comm, mul_left_comm, mul_assoc] using hadd
  exact h3.trans h4

/-- Bijection of `v ↦ (2 * v) % m` on `Finset.Ico 1 m` for any odd `m ≥ 3`. -/
private lemma sum_Ico_mod_two_mul {m : ℕ} (hm_odd : Odd m) (hm3 : 3 ≤ m) (f : ℕ → ℕ) :
    ∑ v ∈ Finset.Ico 1 m, f ((2 * v) % m) = ∑ r ∈ Finset.Ico 1 m, f r := by
  refine Finset.sum_bij (fun v _ => (2 * v) % m) ?_ ?_ ?_ ?_
  · intro v hv
    rcases Finset.mem_Ico.mp hv with ⟨hv1, hvm⟩
    have hne : (2 * v) % m ≠ 0 := by
      intro h0
      have hdvd : m ∣ 2 * v := Nat.dvd_of_mod_eq_zero h0
      have hcop : Nat.Coprime m 2 := by
        rcases hm_odd with ⟨t, rfl⟩
        exact (Nat.coprime_two_right).mpr (by exact ⟨t, rfl⟩)
      have hmv : m ∣ v := hcop.dvd_of_dvd_mul_left hdvd
      exact absurd (Nat.le_of_dvd (by omega) hmv) (by omega)
    exact Finset.mem_Ico.mpr ⟨Nat.pos_of_ne_zero hne, Nat.mod_lt _ (by omega)⟩
  · intro v₁ hv₁ v₂ hv₂ heq
    rcases Finset.mem_Ico.mp hv₁ with ⟨_, h1⟩
    rcases Finset.mem_Ico.mp hv₂ with ⟨_, h2⟩
    by_cases c1 : 2 * v₁ < m <;> by_cases c2 : 2 * v₂ < m
    · rw [Nat.mod_eq_of_lt c1, Nat.mod_eq_of_lt c2] at heq; omega
    · rw [Nat.mod_eq_of_lt c1, show (2 * v₂) % m = 2 * v₂ - m by
        rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]] at heq
      rcases hm_odd with ⟨t, rfl⟩; omega
    · rw [Nat.mod_eq_of_lt c2, show (2 * v₁) % m = 2 * v₁ - m by
        rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]] at heq
      rcases hm_odd with ⟨t, rfl⟩; omega
    · rw [show (2 * v₁) % m = 2 * v₁ - m by
            rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)],
          show (2 * v₂) % m = 2 * v₂ - m by
            rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]] at heq
      omega
  · intro r hr
    rcases Finset.mem_Ico.mp hr with ⟨hr1, hrm⟩
    by_cases heven : r % 2 = 0
    · refine ⟨r / 2, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, ?_⟩
      rw [show 2 * (r / 2) = r by omega, Nat.mod_eq_of_lt hrm]
    · rcases hm_odd with ⟨t, ht⟩
      refine ⟨(r + m) / 2, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, ?_⟩
      rw [show 2 * ((r + m) / 2) = r + m by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hrm]
  · intro _ _; rfl

/-- Adams divisibility for `B_{2p}`: `(p : ℤ) ∣ (6 * I - 5)`. -/
private lemma adams_two_mul_prime {p : ℕ} (hp : p.Prime) (h3 : 3 < p)
    {I : ℤ} (hI : bernoulli (2 * p) = ((6 * I - 5 : ℤ) : ℚ) / 6) :
    (p : ℤ) ∣ (6 * I - 5) := by
  have : Fact p.Prime := ⟨hp⟩
  have hp_odd : Odd p := hp.odd_of_ne_two (by omega)
  -- Step 1: p^2 ∣ S := ∑ v ∈ Ico 1 p, v^(2*p)
  set S : ℕ := ∑ v ∈ Finset.Ico 1 p, v ^ (2 * p)
  have h2S : 2 ^ (2 * p) * S ≡ S [MOD p ^ 2] := by
    have hmul : 2 ^ (2 * p) * S = ∑ v ∈ Finset.Ico 1 p, (2 * v) ^ (2 * p) := by
      simp only [S, Finset.mul_sum, mul_pow]
    rw [hmul]
    have hterm :
        ∑ v ∈ Finset.Ico 1 p, (2 * v) ^ (2 * p) ≡
        ∑ v ∈ Finset.Ico 1 p, ((2 * v) % p) ^ (2 * p) [MOD p ^ 2] := by
      refine modEq_sum _ _ _ _ fun v _ => ?_
      have hdiv : 2 * v = (2 * v) % p + ((2 * v) / p) * p := by
        have := Nat.mod_add_div (2 * v) p
        linarith
      conv_lhs => rw [hdiv]
      rw [show 2 * p = p * 2 by ring, pow_mul, pow_mul]
      exact (pow_prime_add_mul_modEq p ((2 * v) % p) ((2 * v) / p)).pow 2
    rw [sum_Ico_mod_two_mul hp_odd (by omega) (fun r => r ^ (2 * p))] at hterm
    exact hterm
  have hp2_dvd_S : p ^ 2 ∣ S := by
    have hsub : p ^ 2 ∣ (2 ^ (2 * p) - 1) * S := by
      have h1 : 1 ≤ 2 ^ (2 * p) := Nat.one_le_pow _ _ (by decide)
      have h2 : S ≤ 2 ^ (2 * p) * S := Nat.le_mul_of_pos_left S (by omega)
      have hmod := Nat.ModEq.symm h2S
      rw [Nat.modEq_iff_dvd' h2] at hmod
      have heq : 2 ^ (2 * p) * S - S = (2 ^ (2 * p) - 1) * S := by
        rw [Nat.sub_mul, one_mul]
      rwa [heq] at hmod
    have hcop_p : Nat.Coprime (2 ^ (2 * p) - 1) p := by
      refine (Nat.Prime.coprime_iff_not_dvd hp).mpr ?_ |>.symm
      intro hdvd
      have hz : ((2 ^ (2 * p) - 1 : ℕ) : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hdvd
      have h1 : 1 ≤ 2 ^ (2 * p) := Nat.one_le_pow _ _ (by decide)
      rw [Nat.cast_sub h1, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one,
        show 2 * p = p * 2 by ring, pow_mul, ZMod.pow_card] at hz
      have h3z : (3 : ZMod p) = 0 := by
        have : (2 : ZMod p) ^ 2 - 1 = 3 := by norm_num
        rwa [← this]
      have hp_dvd_3 : p ∣ 3 := (ZMod.natCast_eq_zero_iff 3 p).mp h3z
      have hle : p ≤ 3 := Nat.le_of_dvd (by decide) hp_dvd_3
      omega
    exact (hcop_p.pow_right 2).symm.dvd_of_dvd_mul_left hsub
  -- Step 2: Combine with Faulhaber sum_range_pow p (2*p)
  have hfaul := sum_range_pow p (2 * p)
  have hS_eq : (∑ k ∈ Finset.range p, (k : ℚ) ^ (2 * p)) = (S : ℚ) := by
    rw [show Finset.range p = insert 0 (Finset.Ico 1 p) by
      ext x; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega,
      Finset.sum_insert (by simp)]
    simp [S, zero_pow (by omega : 2 * p ≠ 0)]
  rw [hS_eq, Finset.sum_range_succ, Nat.choose_succ_self_right, show 2 * p + 1 - 2 * p = 1 by omega,
    pow_one] at hfaul
  have h2p1_ne : ((2 * p : ℕ) + 1 : ℚ) ≠ 0 := by positivity
  have hlast : bernoulli (2 * p) * ((2 * p + 1 : ℕ) : ℚ) * (p : ℚ) / ((2 * p : ℕ) + 1 : ℚ) =
      (p : ℚ) * bernoulli (2 * p) := by
    push_cast; field_simp [h2p1_ne]
  rw [hlast] at hfaul
  set R : ℚ := ∑ i ∈ Finset.range (2 * p),
    bernoulli i * ((2 * p + 1).choose i : ℚ) * (p : ℚ) ^ (2 * p + 1 - i) / ((2 * p : ℕ) + 1 : ℚ)
  have hp_ne : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have hdiv_eq : bernoulli (2 * p) / (p : ℚ) = (S : ℚ) / (p : ℚ) ^ 2 - R / (p : ℚ) ^ 2 := by
    have : (p : ℚ) * bernoulli (2 * p) = (S : ℚ) - R := by linarith
    field_simp [hp_ne]
    linarith
  -- Both (S : ℚ) / p^2 and R / p^2 have denominator coprime to p!
  have hS_pInt : ¬ p ∣ ((S : ℚ) / (p : ℚ) ^ 2).den := by
    rcases hp2_dvd_S with ⟨c, hc⟩
    have hc_eq : (S : ℚ) / (p : ℚ) ^ 2 = ((c : ℤ) : ℚ) / ((1 : ℕ) : ℚ) := by
      rw [hc]; push_cast; field_simp [hp_ne]
    have hden1 : ((S : ℚ) / (p : ℚ) ^ 2).den = 1 :=
      Nat.dvd_one.mp (hc_eq ▸ rat_div_den_dvd (c : ℤ) 1)
    rw [hden1]
    exact hp.not_dvd_one
  have hR_pInt : ¬ p ∣ (R / (p : ℚ) ^ 2).den := by
    have hcop : ¬ p ∣ (2 * p + 1) := by
      intro hdvd
      have h1 : p ∣ 1 := (Nat.dvd_add_right (dvd_mul_left p 2)).mp hdvd
      exact hp.not_dvd_one h1
    simpa [R] using faulhaber_rem_div_q_sq_pIntegral p (2 * p) ⟨p, by ring⟩ (by omega) hcop
  have hB_pInt : ¬ p ∣ (bernoulli (2 * p) / (p : ℚ)).den := by
    rw [hdiv_eq, sub_eq_add_neg]
    have hc1 := ((Nat.Prime.coprime_iff_not_dvd hp).mpr hS_pInt).symm
    have hc2 := ((Nat.Prime.coprime_iff_not_dvd hp).mpr hR_pInt).symm
    have hsum := Nat.Coprime.of_dvd_left (Rat.add_den_dvd _ _) (hc1.mul_left (by rwa [Rat.neg_den]))
    exact (Nat.Prime.coprime_iff_not_dvd hp).mp hsum.symm
  -- Now bernoulli (2*p) / p = (6*I - 5) / (6*p). If p ∤ (6*I - 5), then p ∣ den!
  by_contra hndvd
  have hcop_num : Nat.Coprime (6 * I - 5).natAbs p := by
    refine ((Nat.Prime.coprime_iff_not_dvd hp).mpr ?_).symm
    intro h
    exact hndvd (Int.natCast_dvd.mpr h)
  have hfrac : bernoulli (2 * p) / (p : ℚ) = ((6 * I - 5 : ℤ) : ℚ) / ((6 * p : ℕ) : ℚ) := by
    rw [hI]; push_cast; ring
  have hden_eq : (bernoulli (2 * p) / (p : ℚ)).den * (6 * I - 5).natAbs =
      (bernoulli (2 * p) / (p : ℚ)).num.natAbs * (6 * p) := by
    have h1 := (Rat.num_div_den (bernoulli (2 * p) / (p : ℚ))).trans hfrac
    have h6p_ne : ((6 * p : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hden_ne : ((bernoulli (2 * p) / (p : ℚ)).den : ℚ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Rat.den_nz _)
    have hmul_q : ((bernoulli (2 * p) / (p : ℚ)).num : ℚ) * ((6 * p : ℕ) : ℚ) =
        ((6 * I - 5 : ℤ) : ℚ) * ((bernoulli (2 * p) / (p : ℚ)).den : ℚ) := by
      field_simp [h6p_ne, hden_ne] at h1
      linarith
    have hmul_z : (bernoulli (2 * p) / (p : ℚ)).num * ((6 * p : ℕ) : ℤ) =
        (6 * I - 5) * ((bernoulli (2 * p) / (p : ℚ)).den : ℤ) := by exact_mod_cast hmul_q
    have habs := congrArg Int.natAbs hmul_z
    simp only [Int.natAbs_mul, Int.natAbs_natCast] at habs
    linarith
  have hp_dvd_prod : p ∣ (bernoulli (2 * p) / (p : ℚ)).den * (6 * I - 5).natAbs := by
    rw [hden_eq]
    exact dvd_mul_of_dvd_right (dvd_mul_left p 6) _
  have hp_dvd_den : p ∣ (bernoulli (2 * p) / (p : ℚ)).den :=
    hcop_num.symm.dvd_of_dvd_mul_right hp_dvd_prod
  exact hB_pInt hp_dvd_den

/-- Sum of odd integers in `[1, q)` for odd `q` equals `((q - 1) / 2) ^ 2`. -/
private lemma sum_odd_lt_eq_sq (m : ℕ) :
    (∑ j ∈ Finset.range m, (2 * j + 1)) = m ^ 2 := by
  induction m with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih]
    ring

/-- Kummer non-divisibility for `B_{2p}` at `q = 2p - 1`: `¬ (q : ℤ) ∣ (6 * I - 5)`. -/
private lemma kummer_two_mul_prime {p : ℕ} (_hp : p.Prime) (hp' : (2 * p - 1).Prime) (h3 : 3 < p)
    {I : ℤ} (hI : bernoulli (2 * p) = ((6 * I - 5 : ℤ) : ℚ) / 6) :
    ¬ ((2 * p - 1 : ℕ) : ℤ) ∣ (6 * I - 5) := by
  set q := 2 * p - 1
  have hq : q.Prime := hp'
  have : Fact q.Prime := ⟨hq⟩
  have hq7 : 7 ≤ q := by omega
  have hq_odd : Odd q := hq.odd_of_ne_two (by omega)
  have h2p : 2 * p = q + 1 := by omega
  -- Step 1: Prove ¬ (q^2 ∣ ∑ v ∈ Ico 1 q, v^(q+1))
  set S : ℕ := ∑ v ∈ Finset.Ico 1 q, v ^ (q + 1)
  have hnot_q2_dvd_S : ¬ (q ^ 2 ∣ S) := by
    have hsum_2 :
        2 ^ (q + 1) * S ≡ S + q * ((q - 1) / 2) ^ 2 [MOD q ^ 2] := by
      have hmul : 2 ^ (q + 1) * S = ∑ v ∈ Finset.Ico 1 q, (2 * v) ^ (q + 1) := by
        simp only [S, Finset.mul_sum, mul_pow]
      rw [hmul]
      have hterm :
          ∑ v ∈ Finset.Ico 1 q, (2 * v) ^ (q + 1) ≡
          ∑ v ∈ Finset.Ico 1 q, (((2 * v) % q) ^ (q + 1) + ((2 * v) / q) * q * ((2 * v) % q)) [MOD q ^ 2] := by
        refine modEq_sum _ _ _ _ fun v _ => ?_
        have hdiv : 2 * v = (2 * v) % q + ((2 * v) / q) * q := by
          have := Nat.mod_add_div (2 * v) q; linarith
        conv_lhs => rw [hdiv]
        exact pow_prime_succ_add_mul_modEq q ((2 * v) % q) ((2 * v) / q) hq
      rw [Finset.sum_add_distrib,
        sum_Ico_mod_two_mul hq_odd (by omega) (fun r => r ^ (q + 1))] at hterm
      -- Evaluate the second sum: for v ∈ Ico 1 q, (2*v)/q is 1 iff 2*v ≥ q, and then (2*v)%q = 2*v - q (odd!)
      have hsec :
          ∑ v ∈ Finset.Ico 1 q, ((2 * v) / q) * q * ((2 * v) % q) = q * ((q - 1) / 2) ^ 2 := by
        have hsplit : Finset.Ico 1 q = Finset.Ico 1 ((q + 1) / 2) ∪ Finset.Ico ((q + 1) / 2) q := by
          ext x; simp only [Finset.mem_Ico, Finset.mem_union]; omega
        have hdisj : Disjoint (Finset.Ico 1 ((q + 1) / 2)) (Finset.Ico ((q + 1) / 2) q) :=
          Finset.Ico_disjoint_Ico_consecutive 1 ((q + 1) / 2) q
        rw [hsplit, Finset.sum_union hdisj]
        have hlo : ∑ v ∈ Finset.Ico 1 ((q + 1) / 2), ((2 * v) / q) * q * ((2 * v) % q) = 0 := by
          refine Finset.sum_eq_zero fun v hv => ?_
          rcases Finset.mem_Ico.mp hv with ⟨_, hlt⟩
          have hdiv0 : (2 * v) / q = 0 := Nat.div_eq_of_lt (by omega)
          simp [hdiv0]
        rw [hlo, zero_add]
        have hhi :
            ∑ v ∈ Finset.Ico ((q + 1) / 2) q, ((2 * v) / q) * q * ((2 * v) % q) =
            q * ∑ j ∈ Finset.range ((q - 1) / 2), (2 * j + 1) := by
          rw [Finset.mul_sum]
          refine Finset.sum_bij (fun v _ => v - (q + 1) / 2) ?_ ?_ ?_ ?_
          · intro v hv
            rcases Finset.mem_Ico.mp hv with ⟨h1, h2⟩
            exact Finset.mem_range.mpr (by omega)
          · intro v₁ hv₁ v₂ hv₂ heq
            rcases Finset.mem_Ico.mp hv₁ with ⟨h1, _⟩
            rcases Finset.mem_Ico.mp hv₂ with ⟨h2, _⟩
            omega
          · intro j hj
            have hjlt := Finset.mem_range.mp hj
            refine ⟨j + (q + 1) / 2, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
          · intro v hv
            rcases Finset.mem_Ico.mp hv with ⟨h1, h2⟩
            have hdiv1 : (2 * v) / q = 1 := by
              rw [show 2 * v = (2 * v - q) + 1 * q by omega,
                Nat.add_mul_div_right _ _ (by omega : 0 < q),
                Nat.div_eq_of_lt (by omega), zero_add]
            have hmod1 : (2 * v) % q = 2 * (v - (q + 1) / 2) + 1 := by
              rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
              rcases hq_odd with ⟨t, ht⟩
              omega
            rw [hdiv1, one_mul, hmod1]
        rw [hhi, sum_odd_lt_eq_sq]
      rwa [hsec] at hterm
    intro hq2_S
    have hL : 2 ^ (q + 1) * S ≡ 0 [MOD q ^ 2] :=
      Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_right hq2_S _)
    have hR : S + q * ((q - 1) / 2) ^ 2 ≡ q * ((q - 1) / 2) ^ 2 [MOD q ^ 2] := by
      rcases hq2_S with ⟨t, ht⟩
      rw [ht, Nat.ModEq, Nat.mul_add_mod]
    have hcomb : q * ((q - 1) / 2) ^ 2 ≡ 0 [MOD q ^ 2] := (hR.symm.trans hsum_2.symm).trans hL
    have hq2_dvd : q ^ 2 ∣ q * ((q - 1) / 2) ^ 2 := Nat.modEq_zero_iff_dvd.mp hcomb
    have hq_dvd_sq : q ∣ ((q - 1) / 2) ^ 2 := by
      rw [pow_two] at hq2_dvd
      exact (Nat.mul_dvd_mul_iff_left hq.pos).mp hq2_dvd
    have hq_dvd : q ∣ (q - 1) / 2 := hq.dvd_of_dvd_pow hq_dvd_sq
    have hle := Nat.le_of_dvd (by omega) hq_dvd
    omega
  -- Step 2: Suppose q ∣ (6*I - 5); then via Faulhaber sum_range_pow q (q + 1), q^2 ∣ S!
  intro hqdvd
  have hfaul := sum_range_pow q (q + 1)
  have hS_eq : (∑ k ∈ Finset.range q, (k : ℚ) ^ (q + 1)) = (S : ℚ) := by
    rw [show Finset.range q = insert 0 (Finset.Ico 1 q) by
      ext x; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega,
      Finset.sum_insert (by simp)]
    simp [S, zero_pow (by omega : q + 1 ≠ 0)]
  rw [hS_eq, Finset.sum_range_succ, Nat.choose_succ_self_right, show q + 1 + 1 - (q + 1) = 1 by omega,
    pow_one] at hfaul
  have hq2_ne : ((q + 1 : ℕ) + 1 : ℚ) ≠ 0 := by positivity
  have hlast : bernoulli (q + 1) * ((q + 1 + 1 : ℕ) : ℚ) * (q : ℚ) / ((q + 1 : ℕ) + 1 : ℚ) =
      (q : ℚ) * bernoulli (q + 1) := by
    push_cast; field_simp [hq2_ne]
  rw [hlast] at hfaul
  set R : ℚ := ∑ i ∈ Finset.range (q + 1),
    bernoulli i * ((q + 1 + 1).choose i : ℚ) * (q : ℚ) ^ (q + 1 + 1 - i) / ((q + 1 : ℕ) + 1 : ℚ)
  have hq_ne : (q : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne_zero
  have hS_div : (S : ℚ) / (q : ℚ) ^ 2 = R / (q : ℚ) ^ 2 + bernoulli (q + 1) / (q : ℚ) := by
    have : (S : ℚ) = R + (q : ℚ) * bernoulli (q + 1) := hfaul
    field_simp [hq_ne]
    linarith
  have hR_pInt : ¬ q ∣ (R / (q : ℚ) ^ 2).den := by
    have hcop : ¬ q ∣ (q + 1 + 1) := by
      intro hdvd
      have h2 : q ∣ 2 := (Nat.dvd_add_right (dvd_refl q)).mp (by simpa [add_assoc] using hdvd)
      have := Nat.le_of_dvd (by decide) h2; omega
    have hev : Even (q + 1) := by rcases hq_odd with ⟨t, ht⟩; exact ⟨t + 1, by omega⟩
    simpa [R] using faulhaber_rem_div_q_sq_pIntegral q (q + 1) hev (by omega) hcop
  have hB_pInt : ¬ q ∣ (bernoulli (q + 1) / (q : ℚ)).den := by
    rw [← h2p, hI]
    rcases hqdvd with ⟨c, hc⟩
    rw [hc]
    have heq : ((((q : ℤ) * c : ℤ) : ℚ) / 6) / (q : ℚ) = (c : ℚ) / ((6 : ℕ) : ℚ) := by
      push_cast; field_simp [hq_ne]
    rw [heq]
    have hden_dvd : ((c : ℚ) / ((6 : ℕ) : ℚ)).den ∣ 6 := rat_div_den_dvd c 6
    intro hq_den
    have := Nat.le_of_dvd (by decide) (dvd_trans hq_den hden_dvd)
    omega
  have hS_pInt : ¬ q ∣ ((S : ℚ) / (q : ℚ) ^ 2).den := by
    rw [hS_div]
    have hc1 := ((Nat.Prime.coprime_iff_not_dvd hq).mpr hR_pInt).symm
    have hc2 := ((Nat.Prime.coprime_iff_not_dvd hq).mpr hB_pInt).symm
    have hsum := Nat.Coprime.of_dvd_left (Rat.add_den_dvd _ _) (hc1.mul_left hc2)
    exact (Nat.Prime.coprime_iff_not_dvd hq).mp hsum.symm
  -- But if q ∤ ((S : ℚ) / q^2).den, then q^2 ∣ S!
  have hq2_dvd_S : q ^ 2 ∣ S := by
    have hrat := Rat.num_div_den ((S : ℚ) / (q : ℚ) ^ 2)
    have hden_ne : (((S : ℚ) / (q : ℚ) ^ 2).den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Rat.den_nz _)
    have hmul_q : (((S : ℚ) / (q : ℚ) ^ 2).num : ℚ) * (q : ℚ) ^ 2 =
        (S : ℚ) * (((S : ℚ) / (q : ℚ) ^ 2).den : ℚ) := by
      field_simp [hq_ne, hden_ne] at hrat
      linarith
    have hmul_z : ((S : ℚ) / (q : ℚ) ^ 2).num * ((q ^ 2 : ℕ) : ℤ) =
        (S : ℤ) * (((S : ℚ) / (q : ℚ) ^ 2).den : ℤ) := by exact_mod_cast hmul_q
    have habs := congrArg Int.natAbs hmul_z
    simp only [Int.natAbs_mul, Int.natAbs_natCast] at habs
    have hq2_dvd_prod : q ^ 2 ∣ S * ((S : ℚ) / (q : ℚ) ^ 2).den := by
      rw [← habs]; exact dvd_mul_left _ _
    have hcop : Nat.Coprime (q ^ 2) ((S : ℚ) / (q : ℚ) ^ 2).den :=
      ((Nat.Prime.coprime_iff_not_dvd hq).mpr hS_pInt).pow_left 2
    exact hcop.dvd_of_dvd_mul_right hq2_dvd_prod
  exact hnot_q2_dvd_S hq2_dvd_S

private lemma main_theorem (p : ℕ) (hp : p.Prime) (hp' : (2 * p - 1).Prime) (h3 : 3 < p) :
    (OeisA46969.a p / 12).Prime := by
  obtain ⟨I, hI⟩ := vonStaudt_two_mul_prime hp hp' h3
  have hp_dvd : (p : ℤ) ∣ (6 * I - 5) := adams_two_mul_prime hp h3 hI
  have hq_ndvd : ¬ ((2 * p - 1 : ℕ) : ℤ) ∣ (6 * I - 5) := kummer_two_mul_prime hp hp' h3 hI
  obtain ⟨M, hM⟩ := hp_dvd
  have hval :
      bernoulli (2 * p) / (((2 * p) * (2 * p - 1) : ℕ) : ℚ) =
      (M : ℚ) / ((12 * (2 * p - 1) : ℕ) : ℚ) := by
    rw [hI, hM]
    have hp_ne : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
    push_cast
    field_simp [hp_ne]
    ring
  -- M.natAbs is coprime to 12 * (2 * p - 1)
  have hcop_2 : ¬ (2 ∣ M.natAbs) := by
    intro h2
    have h2z : (2 : ℤ) ∣ (6 * I - 5) := by
      rw [hM]; exact dvd_mul_of_dvd_right (Int.natCast_dvd.mpr h2) _
    omega
  have hcop_3 : ¬ (3 ∣ M.natAbs) := by
    intro h3d
    have h3z : (3 : ℤ) ∣ (6 * I - 5) := by
      rw [hM]; exact dvd_mul_of_dvd_right (Int.natCast_dvd.mpr h3d) _
    omega
  have hcop_q : ¬ ((2 * p - 1) ∣ M.natAbs) := by
    intro hqd
    apply hq_ndvd
    rw [hM]
    exact dvd_mul_of_dvd_right (Int.natCast_dvd.mpr hqd) _
  have hcop_all : Nat.Coprime M.natAbs (12 * (2 * p - 1)) := by
    have c2 : Nat.Coprime M.natAbs 2 := ((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr hcop_2).symm
    have c3 : Nat.Coprime M.natAbs 3 := ((Nat.Prime.coprime_iff_not_dvd Nat.prime_three).mpr hcop_3).symm
    have cq : Nat.Coprime M.natAbs (2 * p - 1) := ((Nat.Prime.coprime_iff_not_dvd hp').mpr hcop_q).symm
    have c12 : Nat.Coprime M.natAbs 12 := by
      rw [show (12 : ℕ) = 2 * 2 * 3 by rfl]
      exact (c2.mul_right c2).mul_right c3
    exact c12.mul_right cq
  have hden_eq : (bernoulli (2 * p) / (((2 * p) * (2 * p - 1) : ℕ) : ℚ)).den = 12 * (2 * p - 1) := by
    rw [hval]
    set D : ℕ := 12 * (2 * p - 1)
    have hD_ne : (D : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have h1 : ((M : ℚ) / (D : ℚ)).den ∣ D := rat_div_den_dvd M D
    have h2 : D ∣ ((M : ℚ) / (D : ℚ)).den := by
      have hrat := Rat.num_div_den ((M : ℚ) / (D : ℚ))
      have hden_ne : (((M : ℚ) / (D : ℚ)).den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Rat.den_nz _)
      have hmul_q : (((M : ℚ) / (D : ℚ)).num : ℚ) * (D : ℚ) =
          (M : ℚ) * (((M : ℚ) / (D : ℚ)).den : ℚ) := by
        field_simp [hD_ne, hden_ne] at hrat
        linarith
      have hmul_z : ((M : ℚ) / (D : ℚ)).num * (D : ℤ) =
          M * (((M : ℚ) / (D : ℚ)).den : ℤ) := by exact_mod_cast hmul_q
      have habs := congrArg Int.natAbs hmul_z
      simp only [Int.natAbs_mul, Int.natAbs_natCast] at habs
      have hD_dvd : D ∣ M.natAbs * ((M : ℚ) / (D : ℚ)).den := by
        rw [← habs]; exact dvd_mul_left _ _
      exact hcop_all.symm.dvd_of_dvd_mul_left hD_dvd
    exact Nat.dvd_antisymm h1 h2
  have hap : OeisA46969.a p = 12 * (2 * p - 1) := by
    unfold OeisA46969.a
    rw [if_neg (by omega)]
    exact hden_eq
  rw [hap, Nat.mul_div_right _ (by decide : 0 < 12)]
  exact hp'

end OeisA46969Proof

theorem OeisA46969.conjecture1 (p : ℕ) (hp : p.Prime) (hp' : (2 * p - 1).Prime) (h3 : 3 < p) :
    (OeisA46969.a p / 12).Prime :=
  OeisA46969Proof.main_theorem p hp hp' h3

#print axioms OeisA46969.conjecture1
