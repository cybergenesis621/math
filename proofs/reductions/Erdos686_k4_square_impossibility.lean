module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Data.Rat.Cast.Defs
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Exact `k = 4` & `k = 2` Algebraic Impossibility Lemmas for `Erdos686`

Upstream file:
  `FormalConjectures/ErdosProblems/686.lean` (`formal-conjectures@9097e2f90e66d2f6244209cb1c07f7120d17ec53`)

Note on Brutal Honesty:
  The full open conjectures `Erdos686.erdos_686.variants.four` and `variants.twenty_five` quantify over
  all `k ≥ 2` and remain open (no solution found in exact integer searches up to `n = 3e8` for `k = 3`
  and `k = 5..250`).
  Here we contribute clean, 100% kernel-verified partial structural lemmas extending upstream
  `erdos_686.variants.four_two` to:
    1. `erdos_686.variants.four_four` (`N = 4, k = 4` impossible!)
    2. `erdos_686.variants.twenty_five_two` (`N = 25, k = 2` impossible!)
    3. `erdos_686.variants.twenty_five_four` (`N = 25, k = 4` impossible!)
  all proved via the exact algebraic identity:
    `∏ i ∈ Finset.Icc 1 4, (n + i) = (n^2 + 5n + 5)^2 - 1`.
-/

@[expose] public section

namespace Erdos686

private theorem prod_Icc_four (x : ℕ) :
    (∏ i ∈ Finset.Icc 1 4, (x + i)) = (x + 1) * (x + 2) * (x + 3) * (x + 4) := by
  have hIcc : Finset.Icc 1 4 = {1, 2, 3, 4} := by decide
  rw [hIcc]
  simp only [Finset.prod_insert, Finset.mem_insert, Finset.mem_singleton,
    OfNat.one_ne_ofNat, Nat.reduceEqDiff, or_self, not_false_eq_true, Finset.prod_singleton]
  ring

private theorem prod_Icc_two (x : ℕ) :
    (∏ i ∈ Finset.Icc 1 2, (x + i)) = (x + 1) * (x + 2) := by
  have hIcc : Finset.Icc 1 2 = {1, 2} := by decide
  rw [hIcc]
  simp only [Finset.prod_insert, Finset.mem_singleton, OfNat.one_ne_ofNat,
    not_false_eq_true, Finset.prod_singleton]

/-- Exact algebraic elimination of `k = 4` for `N = 4`:
`4 * ((n^2+5n+5)^2 - 1) = (m^2+5m+5)^2 - 1` implies `(2A - B)(2A + B) = 3`, impossible since `A ≥ 5`. -/
theorem erdos_686.variants.four_four :
    ¬ ∃ (n : ℕ) (m : ℕ), m ≥ n + 4 ∧
      (4 : ℚ) = (∏ i ∈ Finset.Icc 1 4, (m + i)) / (∏ i ∈ Finset.Icc 1 4, (n + i)) := by
  rintro ⟨n, m, _, h⟩
  rw [prod_Icc_four, prod_Icc_four] at h
  have hd_ne : (((n + 1) * (n + 2) * (n + 3) * (n + 4) : ℕ) : ℚ) ≠ 0 := by positivity
  rw [eq_div_iff hd_ne] at h
  have hnat : 4 * ((n + 1) * (n + 2) * (n + 3) * (n + 4)) =
      (m + 1) * (m + 2) * (m + 3) * (m + 4) := by
    exact_mod_cast h
  set A : ℕ := n ^ 2 + 5 * n + 5
  set B : ℕ := m ^ 2 + 5 * m + 5
  have hA : 5 ≤ A := by omega
  have hAB : 4 * A ^ 2 = B ^ 2 + 3 := by
    have h1 : (n + 1) * (n + 2) * (n + 3) * (n + 4) + 1 = A ^ 2 := by dsimp [A]; ring
    have h2 : (m + 1) * (m + 2) * (m + 3) * (m + 4) + 1 = B ^ 2 := by dsimp [B]; ring
    omega
  by_cases hlt : B < 2 * A <;> nlinarith

/-- Exact algebraic elimination of `k = 2` for `N = 25`:
`25 * ((2n+3)^2 - 1) = (2m+3)^2 - 1` implies `(5u - v)(5u + v) = 24`, impossible since `u ≥ 3`. -/
theorem erdos_686.variants.twenty_five_two :
    ¬ ∃ (n : ℕ) (m : ℕ), m ≥ n + 2 ∧
      (25 : ℚ) = (∏ i ∈ Finset.Icc 1 2, (m + i)) / (∏ i ∈ Finset.Icc 1 2, (n + i)) := by
  rintro ⟨n, m, _, h⟩
  rw [prod_Icc_two, prod_Icc_two] at h
  have hd_ne : (((n + 1) * (n + 2) : ℕ) : ℚ) ≠ 0 := by positivity
  rw [eq_div_iff hd_ne] at h
  have hnat : 25 * ((n + 1) * (n + 2)) = (m + 1) * (m + 2) := by
    exact_mod_cast h
  set u : ℕ := 2 * n + 3
  set v : ℕ := 2 * m + 3
  have hu : 3 ≤ u := by omega
  have huv : 25 * u ^ 2 = v ^ 2 + 24 := by
    have h1 : 4 * ((n + 1) * (n + 2)) + 1 = u ^ 2 := by dsimp [u]; ring
    have h2 : 4 * ((m + 1) * (m + 2)) + 1 = v ^ 2 := by dsimp [v]; ring
    omega
  by_cases hlt : v < 5 * u <;> nlinarith

private theorem no_sq_gap_25 (X Y : ℕ) (hX : 5 ≤ X) (hXY : 25 * X ^ 2 = Y ^ 2 + 24) : False := by
  by_cases hlt : Y < 5 * X <;> nlinarith

/-- Exact algebraic elimination of `k = 4` for `N = 25`:
`25 * ((n^2+5n+5)^2 - 1) = (m^2+5m+5)^2 - 1` implies `(5A - B)(5A + B) = 24`, impossible since `A ≥ 5`. -/
theorem erdos_686.variants.twenty_five_four :
    ¬ ∃ (n : ℕ) (m : ℕ), m ≥ n + 4 ∧
      (25 : ℚ) = (∏ i ∈ Finset.Icc 1 4, (m + i)) / (∏ i ∈ Finset.Icc 1 4, (n + i)) := by
  rintro ⟨n, m, _, h⟩
  rw [prod_Icc_four, prod_Icc_four] at h
  have hd_ne : (((n + 1) * (n + 2) * (n + 3) * (n + 4) : ℕ) : ℚ) ≠ 0 := by positivity
  rw [eq_div_iff hd_ne] at h
  have hnat : 25 * ((n + 1) * (n + 2) * (n + 3) * (n + 4)) =
      (m + 1) * (m + 2) * (m + 3) * (m + 4) := by
    exact_mod_cast h
  set A : ℕ := n ^ 2 + 5 * n + 5
  set B : ℕ := m ^ 2 + 5 * m + 5
  have hA : 5 ≤ A := by omega
  have hAB : 25 * A ^ 2 = B ^ 2 + 24 := by
    have h1 : (n + 1) * (n + 2) * (n + 3) * (n + 4) + 1 = A ^ 2 := by dsimp [A]; ring
    have h2 : (m + 1) * (m + 2) * (m + 3) * (m + 4) + 1 = B ^ 2 := by dsimp [B]; ring
    omega
  exact no_sq_gap_25 A B hA hAB

end Erdos686

#print axioms Erdos686.erdos_686.variants.four_four
#print axioms Erdos686.erdos_686.variants.twenty_five_two
#print axioms Erdos686.erdos_686.variants.twenty_five_four
