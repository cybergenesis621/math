module

import all Init.Data.Nat.Power2.Basic
public import Mathlib.NumberTheory.ArithmeticFunction.Misc
public import Mathlib.NumberTheory.FactorisationProperties
public import Mathlib.NumberTheory.SumPrimeReciprocals
public import Mathlib.Data.Nat.Bitwise
public import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

/-!
# Exact Bidirectional Equivalence Between `OeisA215926.conjecture_1` and `AlmostPerfectNumbers`

Inlined byte-exact definitions from:
- `FormalConjectures/OEIS/215926.lean` (`OeisA215926.a`)
- `FormalConjectures/Wikipedia/AlmostPerfectNumbers.lean` (`AlmostPerfectNumbers.AlmostPerfect`)

Main kernel-verified theorems:
1. `even_a_mem`: For every even `n ≥ 2`, `OeisA215926.a n ∈ {1, 2, 3}` (resolves `conjecture_1`
   unconditionally for all even integers `n ≥ 2`).
2. `conjecture_1_of_not_exists_almost_perfect`: Non-existence of non-power-of-2 almost perfect
   numbers implies `OeisA215926.conjecture_1`.
3. `not_exists_almost_perfect_of_conjecture_1`: `OeisA215926.conjecture_1` implies non-existence
   of non-power-of-2 almost perfect numbers.
4. `conjecture_1_iff_not_exists_almost_perfect`: Exact bidirectional equivalence between the two
   open conjectures.
-/

@[expose] public section

namespace OeisA215926

/-- Smallest deficient number $k$ such that $k \cdot n$ is non-deficient (perfect or abundant). -/
noncomputable def a (n : ℕ) : ℕ :=
  sInf {k : ℕ | k.Deficient ∧ ((k * n).Perfect ∨ (k * n).Abundant)}

end OeisA215926

namespace AlmostPerfectNumbers

open scoped ArithmeticFunction.sigma

/--
A number is almost perfect if the sum of its divisors is equal to $2n - 1$.
-/
def AlmostPerfect (n : ℕ) : Prop :=
  1 + σ 1 n = 2 * n

end AlmostPerfectNumbers

namespace OeisA215926Equiv

open scoped ArithmeticFunction.sigma
open OeisA215926 AlmostPerfectNumbers

/-! ### Part 1: Elementary `σ 1` characterization of deficient / perfect / abundant numbers -/

private lemma sigma_one_eq_sum_divisors (n : ℕ) : σ 1 n = ∑ d ∈ n.divisors, d := by
  simp [ArithmeticFunction.sigma_apply]

private lemma sigma_one_eq_properDivisors_add {n : ℕ} (_hn : 0 < n) :
    σ 1 n = (∑ i ∈ n.properDivisors, i) + n := by
  rw [sigma_one_eq_sum_divisors, Nat.sum_divisors_eq_sum_properDivisors_add_self]

private lemma deficient_iff_sigma {n : ℕ} :
    n.Deficient ↔ 0 < n ∧ σ 1 n < 2 * n := by
  constructor
  · intro h
    have hn : 0 < n := by
      by_contra h0
      have hn0 : n = 0 := by omega
      subst hn0
      simp [Nat.Deficient] at h
    refine ⟨hn, ?_⟩
    rw [sigma_one_eq_properDivisors_add hn]
    have h' : ∑ i ∈ n.properDivisors, i < n := h
    omega
  · rintro ⟨hn, hsig⟩
    rw [sigma_one_eq_properDivisors_add hn] at hsig
    change ∑ i ∈ n.properDivisors, i < n
    omega

private lemma nonDeficient_iff_sigma {n : ℕ} :
    (n.Perfect ∨ n.Abundant) ↔ 0 < n ∧ 2 * n ≤ σ 1 n := by
  constructor
  · rintro (hp | ha)
    · have hn : 0 < n := hp.2
      refine ⟨hn, ?_⟩
      rw [sigma_one_eq_properDivisors_add hn, hp.1]
      omega
    · have hn : 0 < n := by
        by_contra h0
        have hn0 : n = 0 := by omega
        subst hn0
        simp [Nat.Abundant] at ha
      refine ⟨hn, ?_⟩
      rw [sigma_one_eq_properDivisors_add hn]
      have ha' : n < ∑ i ∈ n.properDivisors, i := ha
      omega
  · rintro ⟨hn, hsig⟩
    rw [sigma_one_eq_properDivisors_add hn] at hsig
    rcases eq_or_lt_of_le (show n ≤ ∑ i ∈ n.properDivisors, i by omega) with heq | hlt
    · exact Or.inl ⟨heq.symm, hn⟩
    · exact Or.inr hlt

private lemma sigma_one_pos {n : ℕ} (hn : 0 < n) : 0 < σ 1 n := by
  rw [sigma_one_eq_properDivisors_add hn]
  omega

private lemma sigma_one_two_pow (m : ℕ) : 1 + σ 1 (2 ^ m) = 2 * 2 ^ m := by
  rw [ArithmeticFunction.sigma_one_apply_prime_pow Nat.prime_two]
  induction m with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ]
    omega

private lemma deficient_two_pow (m : ℕ) : (2 ^ m).Deficient := by
  rw [deficient_iff_sigma]
  have hpow : 0 < 2 ^ m := Nat.two_pow_pos m
  have hsig := sigma_one_two_pow m
  omega

private lemma sigma_one_prime {p : ℕ} (hp : p.Prime) : σ 1 p = p + 1 := by
  have h := ArithmeticFunction.sigma_one_apply_prime_pow hp (i := 1)
  simp [Finset.sum_range_succ] at h
  omega

private lemma dvd_mul_split {d a b : ℕ} (hdvd : d ∣ a * b) :
    ∃ d1 d2, d1 ∣ a ∧ d2 ∣ b ∧ d = d1 * d2 := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · rcases Nat.eq_zero_or_pos a with rfl | ha
    · exact ⟨0, 1, dvd_refl 0, one_dvd b, by ring⟩
    · have hb : b = 0 := by
        have h0 : a * b = 0 := zero_dvd_iff.mp hdvd
        rcases mul_eq_zero.mp h0 with ha0 | hb0
        · omega
        · exact hb0
      subst hb
      exact ⟨1, 0, one_dvd a, dvd_refl 0, by ring⟩
  · let g := Nat.gcd d a
    have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left a hd
    have hg_d : g ∣ d := Nat.gcd_dvd_left d a
    have hg_a : g ∣ a := Nat.gcd_dvd_right d a
    refine ⟨g, d / g, hg_a, ?_, (Nat.mul_div_cancel' hg_d).symm⟩
    have hcop : Nat.Coprime (d / g) (a / g) := Nat.coprime_div_gcd_div_gcd hg_pos
    have hdvd' : d / g ∣ (a / g) * b := by
      rcases hdvd with ⟨k, hk⟩
      have h1 : g * (d / g) * k = g * ((a / g) * b) := by
        calc g * (d / g) * k = d * k := by rw [Nat.mul_div_cancel' hg_d]
          _ = a * b := hk.symm
          _ = g * (a / g) * b := by rw [Nat.mul_div_cancel' hg_a]
          _ = g * ((a / g) * b) := by ring
      have h2 : (d / g) * k = (a / g) * b := Nat.eq_of_mul_eq_mul_left hg_pos (by
        calc g * ((d / g) * k) = g * (d / g) * k := by ring
          _ = g * ((a / g) * b) := h1)
      exact ⟨k, h2.symm⟩
    exact hcop.dvd_of_dvd_mul_left hdvd'

private lemma sigma_one_submultiplicative (a b : ℕ) : σ 1 (a * b) ≤ σ 1 a * σ 1 b := by
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · simp
  rcases Nat.eq_zero_or_pos b with rfl | hb
  · simp
  rw [sigma_one_eq_sum_divisors, sigma_one_eq_sum_divisors, sigma_one_eq_sum_divisors]
  have hsub : (a * b).divisors ⊆ (a.divisors ×ˢ b.divisors).image (fun p : ℕ × ℕ => p.1 * p.2) := by
    intro d hd
    rw [Nat.mem_divisors] at hd
    rcases dvd_mul_split hd.1 with ⟨d1, d2, hd1, hd2, hmul⟩
    rw [Finset.mem_image]
    refine ⟨(d1, d2), ?_, hmul.symm⟩
    rw [Finset.mem_product, Nat.mem_divisors, Nat.mem_divisors]
    exact ⟨⟨hd1, ha.ne'⟩, ⟨hd2, hb.ne'⟩⟩
  calc ∑ d ∈ (a * b).divisors, d
      ≤ ∑ d ∈ (a.divisors ×ˢ b.divisors).image (fun p : ℕ × ℕ => p.1 * p.2), d :=
        Finset.sum_le_sum_of_subset hsub
    _ ≤ ∑ p ∈ a.divisors ×ˢ b.divisors, p.1 * p.2 := Finset.sum_image_le_of_nonneg (fun _ _ => Nat.zero_le _)
    _ = (∑ d1 ∈ a.divisors, d1) * (∑ d2 ∈ b.divisors, d2) := by
        rw [Finset.sum_product, Finset.sum_mul]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.mul_sum]

private lemma sigma_one_ratio_mono_of_dvd {d m : ℕ} (hdvd : d ∣ m) (hm : 0 < m) :
    σ 1 d * m ≤ σ 1 m * d := by
  rcases hdvd with ⟨q, rfl⟩
  have hd : 0 < d := Nat.pos_of_mul_pos_right hm
  have hq : 0 < q := Nat.pos_of_mul_pos_left hm
  have hstep : σ 1 d * q ≤ σ 1 (d * q) := by
    rw [sigma_one_eq_sum_divisors, sigma_one_eq_sum_divisors, Finset.sum_mul]
    have hsub : d.divisors.image (· * q) ⊆ (d * q).divisors := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨u, hu, rfl⟩
      rw [Nat.mem_divisors] at hu ⊢
      exact ⟨mul_dvd_mul_right hu.1 q, hm.ne'⟩
    calc ∑ u ∈ d.divisors, u * q
        = ∑ x ∈ d.divisors.image (· * q), x := by
          rw [Finset.sum_image]
          intro u _ v _ huv
          exact Nat.eq_of_mul_eq_mul_right hq huv
      _ ≤ ∑ x ∈ (d * q).divisors, x := Finset.sum_le_sum_of_subset hsub
  calc σ 1 d * (d * q) = (σ 1 d * q) * d := by ring
    _ ≤ σ 1 (d * q) * d := Nat.mul_le_mul_right d hstep

private lemma sigma_one_ge_add_one {n : ℕ} (hn : 2 ≤ n) : n + 1 ≤ σ 1 n := by
  rw [sigma_one_eq_sum_divisors]
  have hsub : ({1, n} : Finset ℕ) ⊆ n.divisors := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact Nat.one_mem_divisors.mpr (by omega)
    · exact Nat.mem_divisors.mpr ⟨dvd_refl x, by omega⟩
  have h1n : (1 : ℕ) ≠ n := by omega
  calc n + 1 = ∑ x ∈ ({1, n} : Finset ℕ), x := by
        rw [Finset.sum_pair h1n]; omega
    _ ≤ ∑ x ∈ n.divisors, x := Finset.sum_le_sum_of_subset hsub

private lemma three_mem_target_of_even {n : ℕ} (hn : 2 ≤ n) (heven : Even n) :
    3 ∈ {k : ℕ | k.Deficient ∧ ((k * n).Perfect ∨ (k * n).Abundant)} := by
  refine ⟨?_, ?_⟩
  · rw [deficient_iff_sigma]
    have h3 : σ 1 3 = 4 := sigma_one_prime Nat.prime_three
    omega
  · rw [nonDeficient_iff_sigma]
    have hpos : 0 < 3 * n := by omega
    refine ⟨hpos, ?_⟩
    rcases heven with ⟨r, hr⟩
    have h6 : 6 ∣ 3 * n := ⟨r, by omega⟩
    have hsig6 : σ 1 6 = 12 := by
      have hcop : Nat.Coprime 2 3 := by decide
      have hmul : σ 1 (2 * 3) = σ 1 2 * σ 1 3 :=
        ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hcop
      have h2 : σ 1 2 = 3 := sigma_one_prime Nat.prime_two
      have h3 : σ 1 3 = 4 := sigma_one_prime Nat.prime_three
      simpa [h2, h3] using hmul
    have hmono := sigma_one_ratio_mono_of_dvd h6 hpos
    rw [hsig6] at hmono
    omega

private lemma target_nonempty {n : ℕ} (hn : 2 ≤ n) :
    {k : ℕ | k.Deficient ∧ ((k * n).Perfect ∨ (k * n).Abundant)}.Nonempty := by
  rcases Nat.even_or_odd n with heven | hodd
  · exact ⟨3, three_mem_target_of_even hn heven⟩
  · refine ⟨2 ^ n, deficient_two_pow n, ?_⟩
    rw [nonDeficient_iff_sigma]
    have hpow : n < 2 ^ n := Nat.lt_two_pow_self
    have hpos : 0 < 2 ^ n * n := Nat.mul_pos (Nat.two_pow_pos n) (by omega)
    refine ⟨hpos, ?_⟩
    have hcop : Nat.Coprime (2 ^ n) n :=
      (Nat.prime_two.coprime_iff_not_dvd.mpr (by
        intro h2
        rcases hodd with ⟨r, hr⟩
        rcases h2 with ⟨s, hs⟩
        omega)).pow_left n
    rw [ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hcop]
    have hsig2 := sigma_one_two_pow n
    have hsign := sigma_one_ge_add_one hn
    nlinarith

/-! ### Part 2: Unconditional resolution for all even `n ≥ 2` -/

/-- Unconditionally resolves `OeisA215926.conjecture_1` for every even `n ≥ 2`. -/
theorem even_a_mem (n : ℕ) (hn : 2 ≤ n) (heven : Even n) :
    a n = 1 ∨ a n = 2 ∨ a n = 3 := by
  have hmem : a n ∈ {k : ℕ | k.Deficient ∧ ((k * n).Perfect ∨ (k * n).Abundant)} :=
    Nat.sInf_mem (target_nonempty hn)
  have hle : a n ≤ 3 := Nat.sInf_le (three_mem_target_of_even hn heven)
  have hpos : 0 < a n := (deficient_iff_sigma.mp hmem.1).1
  omega

/-! ### Part 3: Direction `←` (`¬ exists_almost_perfect_not_power_of_two → conjecture_1`) -/

private lemma isPowerOfTwo_iff_exists_pow (k : ℕ) :
    k.isPowerOfTwo ↔ ∃ r : ℕ, k = 2 ^ r := by
  rfl

private lemma sigma_lt_pow2_of_not_almostPerfect {k m : ℕ}
    (hdef : k.Deficient) (hnotap : ¬ AlmostPerfect k)
    (hlt : k < 2 ^ (m + 1)) :
    σ 1 k * 2 ^ m < σ 1 (2 ^ m) * k := by
  have hsig_lt : σ 1 k < 2 * k := (deficient_iff_sigma.mp hdef).2
  have hsig_ne : 1 + σ 1 k ≠ 2 * k := hnotap
  have hsig_le : σ 1 k + 2 ≤ 2 * k := by omega
  have hpow2 : 1 + σ 1 (2 ^ m) = 2 * 2 ^ m := sigma_one_two_pow m
  have hlt' : k < 2 * 2 ^ m := by simpa [pow_succ'] using hlt
  nlinarith

/-- If no non-power-of-2 almost perfect number exists, then `OeisA215926.conjecture_1` holds. -/
theorem conjecture_1_of_not_exists_almost_perfect
    (hno : ¬ ∃ k : ℕ, AlmostPerfect k ∧ ¬ ∃ r : ℕ, k = 2 ^ r)
    (n : ℕ) (hn : 2 ≤ n) :
    a n = 1 ∨ a n = 3 ∨ (a n).isPowerOfTwo := by
  rcases Nat.even_or_odd n with heven | hodd
  · rcases even_a_mem n hn heven with h1 | h2 | h3
    · exact Or.inl h1
    · exact Or.inr (Or.inr (by rw [h2]; exact ⟨1, by norm_num⟩))
    · exact Or.inr (Or.inl h3)
  · by_contra hbad
    push Not at hbad
    rcases hbad with ⟨hne1, hne3, hnotpow⟩
    set k := a n with hk_def
    have hmem : k ∈ {j : ℕ | j.Deficient ∧ ((j * n).Perfect ∨ (j * n).Abundant)} :=
      Nat.sInf_mem (target_nonempty hn)
    have hk_pos : 0 < k := (deficient_iff_sigma.mp hmem.1).1
    have hnotap : ¬ AlmostPerfect k := fun hap => hno ⟨k, hap, hnotpow⟩
    set m := Nat.log 2 k
    have h2m_le : 2 ^ m ≤ k := Nat.pow_log_le_self 2 hk_pos.ne'
    have h2m_lt : 2 ^ m < k := lt_of_le_of_ne h2m_le (fun heq => hnotpow ⟨m, heq.symm⟩)
    have hk_lt : k < 2 ^ (m + 1) := Nat.lt_pow_succ_log_self (by decide) k
    have hcmp : σ 1 k * 2 ^ m < σ 1 (2 ^ m) * k :=
      sigma_lt_pow2_of_not_almostPerfect hmem.1 hnotap hk_lt
    have hcop : Nat.Coprime (2 ^ m) n :=
      (Nat.prime_two.coprime_iff_not_dvd.mpr (by
        intro h2
        rcases hodd with ⟨r, hr⟩
        rcases h2 with ⟨s, hs⟩
        omega)).pow_left m
    have hsig_kn : 2 * (k * n) ≤ σ 1 (k * n) := (nonDeficient_iff_sigma.mp hmem.2).2
    have hsub : σ 1 (k * n) ≤ σ 1 k * σ 1 n := sigma_one_submultiplicative k n
    have hsign_pos : 0 < σ 1 n := sigma_one_pos (by omega)
    have hmul_eq : σ 1 (2 ^ m * n) = σ 1 (2 ^ m) * σ 1 n :=
      ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hcop
    have hstrict : 2 * (2 ^ m * n) * k < σ 1 (2 ^ m * n) * k := by
      calc 2 * (2 ^ m * n) * k = 2 * (k * n) * 2 ^ m := by ring
        _ ≤ σ 1 (k * n) * 2 ^ m := Nat.mul_le_mul_right _ hsig_kn
        _ ≤ (σ 1 k * σ 1 n) * 2 ^ m := Nat.mul_le_mul_right _ hsub
        _ = (σ 1 k * 2 ^ m) * σ 1 n := by ring
        _ < (σ 1 (2 ^ m) * k) * σ 1 n := Nat.mul_lt_mul_of_pos_right hcmp hsign_pos
        _ = σ 1 (2 ^ m * n) * k := by rw [hmul_eq]; ring
    have h2m_nondef : 2 * (2 ^ m * n) ≤ σ 1 (2 ^ m * n) := by
      have := Nat.lt_of_mul_lt_mul_right hstrict
      omega
    have h2m_mem : 2 ^ m ∈ {j : ℕ | j.Deficient ∧ ((j * n).Perfect ∨ (j * n).Abundant)} := by
      refine ⟨deficient_two_pow m, ?_⟩
      rw [nonDeficient_iff_sigma]
      exact ⟨Nat.mul_pos (Nat.two_pow_pos m) (by omega), h2m_nondef⟩
    have hle : k ≤ 2 ^ m := Nat.sInf_le h2m_mem
    omega

/-! ### Part 4: Direction `→` (`conjecture_1 → ¬ exists_almost_perfect_not_power_of_two`) -/

private lemma one_add_sum_le_prod_one_add {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) :
    1 + ∑ i ∈ s, f i ≤ ∏ i ∈ s, (1 + f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha]
    have hfa : 0 ≤ f a := hf a (Finset.mem_insert_self a t)
    have hft : ∀ i ∈ t, 0 ≤ f i := fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have hsum_nonneg : 0 ≤ ∑ i ∈ t, f i := Finset.sum_nonneg hft
    have iht := ih hft
    nlinarith

private lemma exists_prime_tail_sum_ge (P : ℕ) (B : ℝ) :
    ∃ Q ≥ P, B ≤ ∑ p ∈ (Finset.Icc P Q).filter Nat.Prime, (1 : ℝ) / (p : ℝ) := by
  by_contra h
  push Not at h
  -- If all tail sums over primes in [P, Q] are bounded by B, then ∑_{p prime} 1/p is summable!
  have hhead_nonneg : 0 ≤ ∑ p ∈ (Finset.range P).filter Nat.Prime, (1 : ℝ) / (p : ℝ) :=
    Finset.sum_nonneg fun p _ => by positivity
  set C := max B 0 + ∑ p ∈ (Finset.range P).filter Nat.Prime, (1 : ℝ) / (p : ℝ)
  have hsummable : Summable (fun p : Nat.Primes => (1 : ℝ) / (p : ℝ)) := by
    refine summable_of_sum_le (fun p => by positivity) (c := C) fun s => ?_
    let Q := max P (s.sup (fun p : Nat.Primes => (p : ℕ)))
    have hsub : s.image (fun p : Nat.Primes => (p : ℕ)) ⊆
        (Finset.range P).filter Nat.Prime ∪ (Finset.Icc P Q).filter Nat.Prime := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨p, hp, rfl⟩
      rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
      by_cases hlt : (p : ℕ) < P
      · exact Or.inl ⟨Finset.mem_range.mpr hlt, p.2⟩
      · right
        refine ⟨Finset.mem_Icc.mpr ⟨by omega, ?_⟩, p.2⟩
        exact le_trans (Finset.le_sup (f := fun q : Nat.Primes => (q : ℕ)) hp) (le_max_right P _)
    have hdisj : Disjoint ((Finset.range P).filter Nat.Prime) ((Finset.Icc P Q).filter Nat.Prime) := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      have h1 := (Finset.mem_range.mp (Finset.mem_filter.mp hx1).1)
      have h2 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hx2).1).1
      omega
    calc ∑ p ∈ s, (1 : ℝ) / (p : ℝ)
        = ∑ x ∈ s.image (fun p : Nat.Primes => (p : ℕ)), (1 : ℝ) / (x : ℝ) := by
          rw [Finset.sum_image]
          intro p _ q _ hpq
          exact Subtype.ext hpq
      _ ≤ ∑ x ∈ (Finset.range P).filter Nat.Prime ∪ (Finset.Icc P Q).filter Nat.Prime,
            (1 : ℝ) / (x : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
      _ = (∑ x ∈ (Finset.range P).filter Nat.Prime, (1 : ℝ) / (x : ℝ)) +
            (∑ x ∈ (Finset.Icc P Q).filter Nat.Prime, (1 : ℝ) / (x : ℝ)) :=
          Finset.sum_union hdisj
      _ ≤ (∑ x ∈ (Finset.range P).filter Nat.Prime, (1 : ℝ) / (x : ℝ)) + max B 0 := by
          have hQ := h Q (le_max_left P _)
          linarith [le_max_left B 0]
      _ = C := by ring
  exact Nat.Primes.not_summable_one_div hsummable

private lemma sigma_one_prod_primes (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) :
    σ 1 (∏ p ∈ S, p) = ∏ p ∈ S, (p + 1) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
    have ha_prime : a.Prime := hS a (Finset.mem_insert_self a t)
    have ht_prime : ∀ p ∈ t, p.Prime := fun p hp => hS p (Finset.mem_insert_of_mem hp)
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have hcop : Nat.Coprime a (∏ p ∈ t, p) := by
      refine Nat.Coprime.prod_right fun p hp => ?_
      have hne : a ≠ p := fun h => ha (h ▸ hp)
      exact (Nat.coprime_primes ha_prime (ht_prime p hp)).mpr hne
    rw [ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hcop,
      sigma_one_prime ha_prime, ih ht_prime]

private lemma coprime_prod_of_forall_gt {k : ℕ} (hk : 0 < k) (S : Finset ℕ)
    (hS : ∀ p ∈ S, p.Prime ∧ k < p) :
    Nat.Coprime k (∏ p ∈ S, p) := by
  refine Nat.Coprime.prod_right fun p hp => ?_
  rcases hS p hp with ⟨hp_prime, hkp⟩
  refine (hp_prime.coprime_iff_not_dvd.mpr ?_).symm
  intro hdvd
  exact absurd (Nat.le_of_dvd hk hdvd) (by omega)

/-- `OeisA215926.conjecture_1` implies that no non-power-of-2 almost perfect number exists. -/
theorem not_exists_almost_perfect_of_conjecture_1
    (hconj : ∀ n : ℕ, 2 ≤ n → a n = 1 ∨ a n = 3 ∨ (a n).isPowerOfTwo) :
    ¬ ∃ k : ℕ, AlmostPerfect k ∧ ¬ ∃ r : ℕ, k = 2 ^ r := by
  classical
  intro hex
  let k0 := Nat.find hex
  have hk0_spec : AlmostPerfect k0 ∧ ¬ ∃ r : ℕ, k0 = 2 ^ r := Nat.find_spec hex
  have hk0_min : ∀ j < k0, ¬ (AlmostPerfect j ∧ ¬ ∃ r : ℕ, j = 2 ^ r) :=
    fun j hj => Nat.find_min hex hj
  have hk0_ap : 1 + σ 1 k0 = 2 * k0 := hk0_spec.1
  have hk0_notpow : ¬ ∃ r : ℕ, k0 = 2 ^ r := hk0_spec.2
  have hk0_pos : 0 < k0 := by
    by_contra h0
    have hk0_zero : k0 = 0 := by omega
    rw [hk0_zero] at hk0_ap
    simp at hk0_ap
  have hk0_def : k0.Deficient := by
    rw [deficient_iff_sigma]
    exact ⟨hk0_pos, by omega⟩
  have hk0_ne1 : k0 ≠ 1 := fun h => hk0_notpow ⟨0, by simpa using h⟩
  have hk0_ne2 : k0 ≠ 2 := fun h => hk0_notpow ⟨1, by simpa using h⟩
  have hk0_ne3 : k0 ≠ 3 := by
    intro h
    rw [h] at hk0_ap
    have h3 : σ 1 3 = 4 := sigma_one_prime Nat.prime_three
    omega
  have hk0_ne4 : k0 ≠ 4 := fun h => hk0_notpow ⟨2, by simpa using h⟩
  have hk0_ge5 : 5 ≤ k0 := by omega
  set m := Nat.log 2 k0
  have h2m_le : 2 ^ m ≤ k0 := Nat.pow_log_le_self 2 hk0_pos.ne'
  have h2m_lt : 2 ^ m < k0 := lt_of_le_of_ne h2m_le (fun h => hk0_notpow ⟨m, h.symm⟩)
  have hk0_lt : k0 < 2 ^ (m + 1) := Nat.lt_pow_succ_log_self (by decide) k0
  have h2m_pos : 0 < 2 ^ m := Nat.two_pow_pos m
  have hsig2m : 1 + σ 1 (2 ^ m) = 2 * 2 ^ m := sigma_one_two_pow m
  -- Every deficient j < k0 has σ(j)/j ≤ σ(2^m)/2^m
  have hj_bound : ∀ j < k0, j.Deficient → σ 1 j * 2 ^ m ≤ σ 1 (2 ^ m) * j := by
    intro j hjk hjdef
    by_cases hjpow : ∃ r : ℕ, j = 2 ^ r
    · rcases hjpow with ⟨r, rfl⟩
      have hr_le : r ≤ m := by
        by_contra hgt
        have h1 : m + 1 ≤ r := by omega
        have h2 : 2 ^ (m + 1) ≤ 2 ^ r := Nat.pow_le_pow_right (by decide) h1
        omega
      have hpow_le : 2 ^ r ≤ 2 ^ m := Nat.pow_le_pow_right (by decide) hr_le
      have hsigr : 1 + σ 1 (2 ^ r) = 2 * 2 ^ r := sigma_one_two_pow r
      nlinarith
    · have hj_notap : ¬ AlmostPerfect j := fun hap => hk0_min j hjk ⟨hap, hjpow⟩
      exact le_of_lt (sigma_lt_pow2_of_not_almostPerfect hjdef hj_notap (lt_trans hjk hk0_lt))
  -- Target interval [L, U) for abundance index σ(n)/n
  let L : ℝ := 2 * (k0 : ℝ) / (σ 1 k0 : ℝ)
  let U : ℝ := 2 * ((2 ^ m : ℕ) : ℝ) / (σ 1 (2 ^ m) : ℝ)
  have hsig_k0_pos : (0 : ℝ) < (σ 1 k0 : ℝ) := by exact_mod_cast sigma_one_pos hk0_pos
  have hsig_2m_pos : (0 : ℝ) < (σ 1 (2 ^ m) : ℝ) := by exact_mod_cast sigma_one_pos h2m_pos
  have hL_gt1 : 1 < L := by
    dsimp [L]
    rw [one_lt_div hsig_k0_pos]
    have : σ 1 k0 < 2 * k0 := by omega
    exact_mod_cast this
  have hL_lt_U : L < U := by
    dsimp [L, U]
    rw [div_lt_div_iff₀ hsig_k0_pos hsig_2m_pos]
    have hnat : 2 * k0 * σ 1 (2 ^ m) < 2 * 2 ^ m * σ 1 k0 := by nlinarith
    exact_mod_cast hnat
  have hU_sub_L_pos : 0 < U - L := sub_pos.mpr hL_lt_U
  -- Pick prime lower bound P > max(2, k0) and L / P < U - L (so L * (1 + 1/P) < U)
  obtain ⟨P0, hP0⟩ := exists_nat_gt (L / (U - L))
  let P := max (max 3 (k0 + 1)) (P0 + 1)
  have hP_gt2 : 2 < P := by omega
  have hP_gtk0 : k0 < P := by omega
  have hP_pos : (0 : ℝ) < (P : ℝ) := by exact_mod_cast (show 0 < P by omega)
  have hP_step : L * (1 + 1 / (P : ℝ)) < U := by
    have hP_gt : L / (U - L) < (P : ℝ) := by
      have : (P0 : ℝ) < (P : ℝ) := by exact_mod_cast (show P0 < P by omega)
      linarith
    have hmul : L < (P : ℝ) * (U - L) := (div_lt_iff₀ hU_sub_L_pos).mp hP_gt
    have hdiv : L / (P : ℝ) < U - L := (div_lt_iff₀ hP_pos).mpr (by linarith)
    linarith [show L * (1 + 1 / (P : ℝ)) = L + L / (P : ℝ) by ring]
  -- Define F(Q) = ∏_{p ∈ [P, Q] prime} (1 + 1/p)
  let S : ℕ → Finset ℕ := fun Q => (Finset.Icc P Q).filter Nat.Prime
  let F : ℕ → ℝ := fun Q => ∏ p ∈ S Q, (1 + (1 : ℝ) / (p : ℝ))
  have hexQ : ∃ Q : ℕ, L ≤ F Q := by
    obtain ⟨Q, _, hQ⟩ := exists_prime_tail_sum_ge P (L - 1)
    refine ⟨Q, ?_⟩
    have hprod := one_add_sum_le_prod_one_add (S Q) (fun p => (1 : ℝ) / (p : ℝ))
      (fun p _ => by positivity)
    linarith
  let Q := Nat.find hexQ
  have hFQ_ge : L ≤ F Q := Nat.find_spec hexQ
  have hQ_ge_P : P ≤ Q := by
    by_contra hlt
    have hSempty : S Q = ∅ := by
      ext x
      simp only [S, Finset.mem_filter, Finset.mem_Icc, Finset.notMem_empty, iff_false]
      omega
    have hFQ1 : F Q = 1 := by simp [F, hSempty]
    linarith
  have hQ_pos : 0 < Q := by omega
  have hFQ_prev_lt : F (Q - 1) < L := by
    have := Nat.find_min hexQ (show Q - 1 < Q by omega)
    linarith
  have hQ_prime : Q.Prime := by
    by_contra hnp
    have hSeq : S Q = S (Q - 1) := by
      ext x
      simp only [S, Finset.mem_filter, Finset.mem_Icc]
      constructor
      · rintro ⟨⟨h1, h2⟩, hp⟩
        have hne : x ≠ Q := fun h => hnp (h ▸ hp)
        exact ⟨⟨h1, by omega⟩, hp⟩
      · rintro ⟨⟨h1, h2⟩, hp⟩
        exact ⟨⟨h1, by omega⟩, hp⟩
    have hFeq : F Q = F (Q - 1) := by simp [F, hSeq]
    linarith
  have hQ_not_mem : Q ∉ S (Q - 1) := by
    simp only [S, Finset.mem_filter, Finset.mem_Icc]
    omega
  have hSQ_eq : S Q = insert Q (S (Q - 1)) := by
    ext x
    simp only [S, Finset.mem_insert, Finset.mem_filter, Finset.mem_Icc]
    constructor
    · rintro ⟨⟨h1, h2⟩, hp⟩
      rcases eq_or_lt_of_le h2 with rfl | hlt
      · exact Or.inl rfl
      · exact Or.inr ⟨⟨h1, by omega⟩, hp⟩
    · rintro (rfl | ⟨⟨h1, h2⟩, hp⟩)
      · exact ⟨⟨hQ_ge_P, le_rfl⟩, hQ_prime⟩
      · exact ⟨⟨h1, by omega⟩, hp⟩
  have hFQ_lt_U : F Q < U := by
    have hFQ_eq : F Q = (1 + (1 : ℝ) / (Q : ℝ)) * F (Q - 1) := by
      dsimp [F]
      rw [hSQ_eq, Finset.prod_insert hQ_not_mem]
    have hinv_le : (1 : ℝ) / (Q : ℝ) ≤ 1 / (P : ℝ) := by
      exact one_div_le_one_div_of_le hP_pos (by exact_mod_cast hQ_ge_P)
    have h1_pos : (0 : ℝ) < 1 + 1 / (Q : ℝ) := by positivity
    calc F Q = (1 + 1 / (Q : ℝ)) * F (Q - 1) := hFQ_eq
      _ < (1 + 1 / (Q : ℝ)) * L := mul_lt_mul_of_pos_left hFQ_prev_lt h1_pos
      _ ≤ (1 + 1 / (P : ℝ)) * L := by
          have hL_pos : (0 : ℝ) < L := by linarith
          nlinarith
      _ = L * (1 + 1 / (P : ℝ)) := by ring
      _ < U := hP_step
  -- Define n = ∏_{p ∈ S Q} p
  let n := ∏ p ∈ S Q, p
  have hS_primes : ∀ p ∈ S Q, p.Prime := fun p hp => (Finset.mem_filter.mp hp).2
  have hS_gt : ∀ p ∈ S Q, p.Prime ∧ k0 < p := fun p hp =>
    ⟨(Finset.mem_filter.mp hp).2, lt_of_lt_of_le hP_gtk0 (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).1⟩
  have hQ_mem : Q ∈ S Q := by
    rw [hSQ_eq]; exact Finset.mem_insert_self Q _
  have hn_ge2 : 2 ≤ n := by
    have hQdvd : Q ∣ n := Finset.dvd_prod_of_mem _ hQ_mem
    have hn_pos : 0 < n := Finset.prod_pos fun p hp => (hS_primes p hp).pos
    have hQle : Q ≤ n := Nat.le_of_dvd hn_pos hQdvd
    omega
  have hn_pos : 0 < n := by omega
  have hcop : Nat.Coprime k0 n := coprime_prod_of_forall_gt hk0_pos (S Q) hS_gt
  have hsig_n : σ 1 n = ∏ p ∈ S Q, (p + 1) := sigma_one_prod_primes (S Q) hS_primes
  have hF_eq_ratio : F Q = (σ 1 n : ℝ) / (n : ℝ) := by
    dsimp [F]
    rw [hsig_n]
    push_cast [n]
    rw [← Finset.prod_div_distrib]
    refine Finset.prod_congr rfl fun p hp => ?_
    have hp_pos : (p : ℝ) ≠ 0 := by exact_mod_cast (hS_primes p hp).ne_zero
    field_simp [hp_pos]
  -- Show k0 ∈ target(n)
  have hk0_mem : k0 ∈ {j : ℕ | j.Deficient ∧ ((j * n).Perfect ∨ (j * n).Abundant)} := by
    refine ⟨hk0_def, ?_⟩
    rw [nonDeficient_iff_sigma]
    refine ⟨Nat.mul_pos hk0_pos hn_pos, ?_⟩
    rw [ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hcop]
    have hn_rpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn_pos
    have hL_le : 2 * (k0 : ℝ) / (σ 1 k0 : ℝ) ≤ (σ 1 n : ℝ) / (n : ℝ) := by
      simpa [L, hF_eq_ratio] using hFQ_ge
    have hreal : 2 * (k0 : ℝ) * (n : ℝ) ≤ (σ 1 k0 : ℝ) * (σ 1 n : ℝ) := by
      have h1 := (div_le_div_iff₀ hsig_k0_pos hn_rpos).mp hL_le
      linarith
    have hnat : 2 * k0 * n ≤ σ 1 k0 * σ 1 n := by exact_mod_cast hreal
    simpa [mul_assoc] using hnat
  -- Show no j < k0 is in target(n)
  have hmin : ∀ j ∈ {j : ℕ | j.Deficient ∧ ((j * n).Perfect ∨ (j * n).Abundant)}, k0 ≤ j := by
    intro j hj
    by_contra hlt
    push Not at hlt
    have hj_pos : 0 < j := (deficient_iff_sigma.mp hj.1).1
    have hj_nondef : 2 * (j * n) ≤ σ 1 (j * n) := (nonDeficient_iff_sigma.mp hj.2).2
    have hsub : σ 1 (j * n) ≤ σ 1 j * σ 1 n := sigma_one_submultiplicative j n
    have hjb : σ 1 j * 2 ^ m ≤ σ 1 (2 ^ m) * j := hj_bound j hlt hj.1
    have hn_rpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn_pos
    have hU_gt : (σ 1 n : ℝ) / (n : ℝ) < 2 * ((2 ^ m : ℕ) : ℝ) / (σ 1 (2 ^ m) : ℝ) := by
      simpa [U, hF_eq_ratio] using hFQ_lt_U
    have hreal_lt : (σ 1 n : ℝ) * (σ 1 (2 ^ m) : ℝ) < 2 * ((2 ^ m : ℕ) : ℝ) * (n : ℝ) := by
      have h1 := (div_lt_div_iff₀ hn_rpos hsig_2m_pos).mp hU_gt
      linarith
    have hnat_lt : σ 1 n * σ 1 (2 ^ m) < 2 * 2 ^ m * n := by exact_mod_cast hreal_lt
    have hstrict : 2 * (j * n) * 2 ^ m < 2 * (j * n) * 2 ^ m := by
      calc 2 * (j * n) * 2 ^ m
          ≤ σ 1 (j * n) * 2 ^ m := Nat.mul_le_mul_right _ hj_nondef
        _ ≤ (σ 1 j * σ 1 n) * 2 ^ m := Nat.mul_le_mul_right _ hsub
        _ = (σ 1 j * 2 ^ m) * σ 1 n := by ring
        _ ≤ (σ 1 (2 ^ m) * j) * σ 1 n := Nat.mul_le_mul_right _ hjb
        _ = (σ 1 n * σ 1 (2 ^ m)) * j := by ring
        _ < (2 * 2 ^ m * n) * j := Nat.mul_lt_mul_of_pos_right hnat_lt hj_pos
        _ = 2 * (j * n) * 2 ^ m := by ring
    exact lt_irrefl _ hstrict
  have ha_eq : a n = k0 :=
    le_antisymm (Nat.sInf_le hk0_mem) (le_csInf ⟨k0, hk0_mem⟩ hmin)
  rcases hconj n hn_ge2 with h1 | h3 | hpow
  · exact hk0_ne1 (ha_eq.symm.trans h1)
  · exact hk0_ne3 (ha_eq.symm.trans h3)
  · exact hk0_notpow (ha_eq ▸ hpow)

/-! ### Part 5: Main Bidirectional Equivalence Theorem -/

/--
**Main Theorem (`[CLASS-B]` Exact Bidirectional Equivalence):**
`OeisA215926.conjecture_1` holds for all `n ≥ 2` if and only if no non-power-of-2 almost perfect
number exists (`¬ AlmostPerfectNumbers.exists_almost_perfect_not_power_of_two`).
-/
theorem conjecture_1_iff_not_exists_almost_perfect :
    (∀ n : ℕ, 2 ≤ n → a n = 1 ∨ a n = 3 ∨ (a n).isPowerOfTwo) ↔
      ¬ (∃ k : ℕ, AlmostPerfect k ∧ ¬ ∃ r : ℕ, k = 2 ^ r) :=
  ⟨not_exists_almost_perfect_of_conjecture_1, conjecture_1_of_not_exists_almost_perfect⟩

end OeisA215926Equiv

#print axioms OeisA215926Equiv.even_a_mem
#print axioms OeisA215926Equiv.conjecture_1_iff_not_exists_almost_perfect
