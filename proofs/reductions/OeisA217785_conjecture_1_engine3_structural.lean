module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Polynomial.FieldDivision
public import Mathlib.Algebra.Polynomial.RingDivision
public import Mathlib.Data.Nat.Prime.Infinite
public import Mathlib.Data.Rat.Init
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith

/-!
# Structural Reduction for `OeisA217785.conjecture_1`

Target: `OeisA217785.conjecture_1`
in `FormalConjectures/OEIS/217785.lean`.

Proves four exact structural results for `polyP n s = ∑ k ∈ Finset.range n, (k + 1) * s ^ k`:
1. `conjecture_1_case_two`: Exact `n = 2` case of `OeisA217785.conjecture_1`
   (`{s : ℕ | 0 < s ∧ Nat.Prime (polyP 2 s)}.Infinite`).
2. `no_fixed_prime_divisor`: For ALL `n ≥ 1` and ALL primes `p`, `¬ p ∣ polyP n p`
   (rules out every local Bunyakovsky prime-divisor obstruction across the entire infinite family).
3. `polyP_closed_form`: Exact algebraic telescoping identity
   `(s - 1)^2 * polyP n s = n * s^(n + 1) - (n + 1) * s^n + 1` in `ℤ`.
4. `polyS_2_irreducible_over_Q`: Exact Stickelberger/discriminant irreducibility over `ℚ`
   of the quadratic `n = 3` polynomial `1 + 2X + 3X^2` (`Δ = 2^2 - 4*3*1 = -8 < 0`).
-/

@[expose] public section

namespace OeisA217785Structural

open Polynomial

/-- Exact upstream definition of `OeisA217785.polyP`. -/
def polyP (n s : ℕ) : ℕ :=
  ∑ k ∈ Finset.range n, (k + 1) * s ^ k

/-- Exact `n = 2` evaluation: `polyP 2 s = 1 + 2 * s`. -/
lemma polyP_two (s : ℕ) : polyP 2 s = 1 + 2 * s := by
  simp [polyP, Finset.sum_range_succ]

/-- Exact `n = 2` case of `OeisA217785.conjecture_1`:
there are infinitely many `s > 0` with `polyP 2 s = 1 + 2s` prime. -/
theorem conjecture_1_case_two :
    {s : ℕ | 0 < s ∧ Nat.Prime (polyP 2 s)}.Infinite := by
  rw [Set.infinite_iff_exists_gt]
  intro N
  obtain ⟨p, hp_ge, hp_prime⟩ := Nat.exists_infinite_primes (2 * N + 3)
  have hp_odd : p % 2 = 1 := by
    by_contra heven
    have h2dvd : 2 ∣ p := by omega
    rcases hp_prime.eq_one_or_self_of_dvd 2 h2dvd with h | h <;> omega
  refine ⟨(p - 1) / 2, ⟨by omega, ?_⟩, by omega⟩
  rw [polyP_two]
  have hpeq : 1 + 2 * ((p - 1) / 2) = p := by omega
  rw [hpeq]
  exact hp_prime

/-- For all `n ≥ 1` and all `m ≥ 1`, `polyP n m ≡ 1 [MOD m]`, hence no prime `p` divides `polyP n p`. -/
theorem no_fixed_prime_divisor (n : ℕ) (hn : 1 ≤ n) (p : ℕ) (hp : p.Prime) :
    ¬ p ∣ polyP n p := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have hsplit : polyP (m + 1) p = 1 + ∑ k ∈ Finset.range m, (k + 2) * p ^ (k + 1) := by
    unfold polyP
    rw [Finset.sum_range_succ', add_comm]
    simp only [Nat.zero_add, pow_zero, mul_one]
  have hdvd_sum : p ∣ ∑ k ∈ Finset.range m, (k + 2) * p ^ (k + 1) := by
    refine Finset.dvd_sum fun k _ => ?_
    rw [pow_succ]
    exact dvd_mul_of_dvd_right (dvd_mul_left p _) _
  rw [hsplit]
  intro hdvd
  have h1 : p ∣ 1 := (Nat.dvd_add_left hdvd_sum).mp hdvd
  exact hp.not_dvd_one h1

/-- Exact algebraic telescoping closed form for `polyP n s` over `ℤ`. -/
theorem polyP_closed_form (n s : ℕ) :
    ((s : ℤ) - 1) ^ 2 * (polyP n s : ℤ) =
      (n : ℤ) * (s : ℤ) ^ (n + 1) - ((n : ℤ) + 1) * (s : ℤ) ^ n + 1 := by
  induction n with
  | zero =>
    simp [polyP]
  | succ k ih =>
    have hstep : (polyP (k + 1) s : ℤ) =
        (polyP k s : ℤ) + ((k : ℤ) + 1) * (s : ℤ) ^ k := by
      unfold polyP
      rw [Finset.sum_range_succ]
      push_cast
      ring
    rw [hstep, mul_add, ih]
    push_cast
    ring

/-- The `n = 3` polynomial `1 + 2X + 3X^2` in `ℚ[X]` (matching `OeisA217785.polyS 2`). -/
noncomputable def polyS2Q : ℚ[X] :=
  C (1 : ℚ) + C (2 : ℚ) * X + C (3 : ℚ) * X ^ 2

/-- `polyS2Q` matches the upstream `∑ k ∈ Finset.range 3, C (k + 1) * X ^ k`. -/
lemma polyS2Q_eq_sum :
    polyS2Q = ∑ k ∈ Finset.range 3, C ((k + 1 : ℕ) : ℚ) * X ^ k := by
  simp [polyS2Q, Finset.sum_range_succ, map_ofNat]
  ring

/-- `polyS2Q` has no root in `ℚ` because its discriminant `2^2 - 4 * 3 * 1 = -8 < 0`. -/
private lemma polyS2Q_eval_pos (r : ℚ) : 0 < polyS2Q.eval r := by
  have hev : polyS2Q.eval r = 1 + 2 * r + 3 * r ^ 2 := by
    simp [polyS2Q]
  rw [hev]
  have hsq : (0 : ℚ) ≤ (3 * r + 1) ^ 2 := sq_nonneg _
  nlinarith

private lemma polyS2Q_natDegree : polyS2Q.natDegree = 2 := by
  have h3 : (C (3 : ℚ) * X ^ 2).natDegree = 2 := by
    rw [natDegree_C_mul_X_pow 2 (3 : ℚ) (by norm_num)]
  have h12 : (C (1 : ℚ) + C (2 : ℚ) * X).natDegree ≤ 1 := by
    refine le_trans (natDegree_add_le _ _) ?_
    simp [natDegree_C_mul_X 2 (by norm_num : (2 : ℚ) ≠ 0)]
  unfold polyS2Q
  rw [natDegree_add_eq_right_of_natDegree_lt (by omega), h3]

private lemma polyS2Q_ne_zero : polyS2Q ≠ 0 := by
  intro h
  have h0 := polyS2Q_eval_pos 0
  rw [h, eval_zero] at h0
  exact lt_irrefl 0 h0

/-- Discriminant irreducibility proof: `1 + 2X + 3X^2` is irreducible over `ℚ`. -/
theorem polyS_2_irreducible_over_Q : Irreducible polyS2Q := by
  refine ⟨?_, ?_⟩
  · intro hu
    have hd := Polynomial.natDegree_eq_zero_of_isUnit hu
    rw [polyS2Q_natDegree] at hd
    omega
  · intro a b hab
    have ha0 : a ≠ 0 := fun h => polyS2Q_ne_zero (by rw [hab, h, zero_mul])
    have hb0 : b ≠ 0 := fun h => polyS2Q_ne_zero (by rw [hab, h, mul_zero])
    have hdeg : a.natDegree + b.natDegree = 2 := by
      rw [← natDegree_mul ha0 hb0, ← hab, polyS2Q_natDegree]
    by_cases ha : a.natDegree = 0
    · left
      rw [Polynomial.isUnit_iff]
      refine ⟨a.coeff 0, isUnit_iff_ne_zero.mpr ?_, (Polynomial.eq_C_of_natDegree_eq_zero ha).symm⟩
      intro h0
      apply ha0
      rw [Polynomial.eq_C_of_natDegree_eq_zero ha, h0, map_zero]
    · by_cases hb : b.natDegree = 0
      · right
        rw [Polynomial.isUnit_iff]
        refine ⟨b.coeff 0, isUnit_iff_ne_zero.mpr ?_, (Polynomial.eq_C_of_natDegree_eq_zero hb).symm⟩
        intro h0
        apply hb0
        rw [Polynomial.eq_C_of_natDegree_eq_zero hb, h0, map_zero]
      · exfalso
        have ha1 : a.natDegree = 1 := by omega
        have hlc : a.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr ha0
        have ha_form : a = C a.leadingCoeff * X + C (a.coeff 0) := by
          ext k
          rcases k with _ | _ | k
          · simp
          · simp [Polynomial.leadingCoeff, ha1]
          · simp only [coeff_add, coeff_C_mul_X, coeff_C, Nat.succ_ne_zero, ↓reduceIte, add_zero]
            have hgt : a.natDegree < k + 2 := by omega
            simp [coeff_eq_zero_of_natDegree_lt hgt]
        set r : ℚ := -a.coeff 0 / a.leadingCoeff
        have har : a.eval r = 0 := by
          rw [ha_form]
          simp [r, mul_div_cancel₀ _ hlc]
        have hpr : polyS2Q.eval r = 0 := by
          rw [hab, eval_mul, har, zero_mul]
        exact (ne_of_gt (polyS2Q_eval_pos r)) hpr

end OeisA217785Structural

#print axioms OeisA217785Structural.conjecture_1_case_two
#print axioms OeisA217785Structural.no_fixed_prime_divisor
#print axioms OeisA217785Structural.polyP_closed_form
#print axioms OeisA217785Structural.polyS_2_irreducible_over_Q
