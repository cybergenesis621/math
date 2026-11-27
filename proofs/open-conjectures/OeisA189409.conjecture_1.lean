module

public import FormalConjecturesForMathlib.Data.Nat.Prime.Nth
public import Mathlib.Algebra.Squarefree.Basic
public import Mathlib.Tactic.NormNum

/-!
# Kernel-Verified Disproof of `OeisA189409.conjecture_1`

Upstream target:
  `FormalConjectures/OEIS/189409.lean:58` (`formal-conjectures@9097e2f90e66d2f6244209cb1c07f7120d17ec53`)
  `theorem OeisA189409.conjecture_1 : ∀ n : ℕ, Squarefree (OeisA189409.a n)`
  where `OeisA189409.a n = (Nat.kthPrimorial n) ^ 2 + 1`.

Explicit counterexample (`29^2 ∣ (p_9#)^2 + 1`):
  `n = 9`, `p_9# = 2 * 3 * 5 * 7 * 11 * 13 * 17 * 19 * 23 = 223092870`
  `OeisA189409.a 9 = 223092870 ^ 2 + 1 = 49770428644836901 = 29 * 29 * 59180057841661`
  Since `29 * 29 ∣ OeisA189409.a 9` and `¬ IsUnit (29 : ℕ)`, `OeisA189409.a 9` is not squarefree.

Standalone Lean 4.33.1 proof (`module` + `public import`, standard axioms only).
-/

@[expose] public section

namespace OeisA189409

/-- The sequence $a(n) = (p_n\#)^2 + 1$ (verbatim from `FormalConjectures/OEIS/189409.lean`). -/
noncomputable def a (n : ℕ) : ℕ :=
  (Nat.kthPrimorial n) ^ 2 + 1

private theorem kthPrimorial_nine : Nat.kthPrimorial 9 = 223092870 := by
  simp [Nat.kthPrimorial_succ]

private theorem a_nine : a 9 = 49770428644836901 := by
  rw [a, kthPrimorial_nine]
  norm_num

/-- Exact refutation of `OeisA189409.conjecture_1 : ∀ n : ℕ, Squarefree (a n)`. -/
theorem OMA_disproof : ¬ (∀ n : ℕ, Squarefree (a n)) := by
  intro h
  have h9 : Squarefree (a 9) := h 9
  rw [a_nine] at h9
  have hdvd : 29 * 29 ∣ 49770428644836901 := ⟨59180057841661, by norm_num⟩
  have hunit : IsUnit (29 : ℕ) := h9 29 hdvd
  rw [Nat.isUnit_iff] at hunit
  omega

end OeisA189409

#print axioms OeisA189409.OMA_disproof
