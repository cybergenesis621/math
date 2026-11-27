import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.ZMod.Basic
import Nutz.F3_Rank333_GE20_ZeroHyp

/-!
# Textbook Mathlib Statement Bridge for $R_{\mathbb{F}_3}(\langle 3, 3, 3 \rangle) \ge 20$

Bridges the zero-hypothesis, zero-Mathlib Pure Lean 4 `Init` proof
(`Nutz.F3_Rank333_GE20_ZeroHyp`, `175` modules) directly to the standard textbook
Mathlib formulation over `Matrix (Fin 3) (Fin 3) (ZMod 3)` using standard
`Matrix.mul` (`A * B`), `Finset.sum`, and `•` scalar multiplication.

This guarantees that `Nutz.F3_Rank333_GE20.fullM3` and
`Nutz.F3Substitution.HasBilinearRankLe` faithfully represent standard `3 × 3`
matrix multiplication over `𝔽₃ = ZMod 3` with zero encoding loopholes.
-/

namespace Nutz.F3_Rank333_TextbookBridge

open Nutz.F3Substitution
open Nutz.F3_Rank333_GE20
open Nutz.F3_Rank333_GE20_ZeroHyp

private def toZ3 (x : F3) : ZMod 3 := x
private def ofZ3 (x : ZMod 3) : F3 := x

private lemma ofZ3_add (x y : ZMod 3) : ofZ3 (x + y) = f3Add (ofZ3 x) (ofZ3 y) := by
  decide +revert

private lemma ofZ3_mul (x y : ZMod 3) : ofZ3 (x * y) = f3Mul (ofZ3 x) (ofZ3 y) := by
  decide +revert

private lemma toZ3_add (x y : F3) : toZ3 (f3Add x y) = toZ3 x + toZ3 y := by
  decide +revert

private lemma toZ3_mul (x y : F3) : toZ3 (f3Mul x y) = toZ3 x * toZ3 y := by
  decide +revert

private lemma toZ3_zero : toZ3 f3Zero = 0 := rfl

private lemma sum3_eq_finset_sum (f : Fin 3 → F3) :
    toZ3 (sum3 f) = ∑ i : Fin 3, toZ3 (f i) := by
  simp only [sum3, Fin.sum_univ_three, toZ3_add]
  rfl

private lemma sumFin3_eq_finset_sum : ∀ {k : Nat} (f : Fin k → F3),
    toZ3 (sumFin3 f) = ∑ i : Fin k, toZ3 (f i)
  | 0, _ => by simp [sumFin3, toZ3_zero]
  | m + 1, f => by
    rw [sumFin3, toZ3_add, sumFin3_eq_finset_sum (fun i => f i.castSucc), Fin.sum_univ_castSucc]

private def matToMathlib (A : Mat3) : Matrix (Fin 3) (Fin 3) (ZMod 3) :=
  Matrix.of fun i j => toZ3 (A i j)

private def matOfMathlib (A : Matrix (Fin 3) (Fin 3) (ZMod 3)) : Mat3 :=
  fun i j => ofZ3 (A i j)

private lemma matMul_eq_mathlib (A B : Mat3) :
    matToMathlib (matMul A B) = matToMathlib A * matToMathlib B := by
  ext i j
  simp only [matToMathlib, matMul, Matrix.of_apply, Matrix.mul_apply, sum3_eq_finset_sum, toZ3_mul]

private lemma frob_eq_mathlib (U A : Mat3) :
    toZ3 (frob U A) = ∑ i : Fin 3, ∑ j : Fin 3, matToMathlib U i j * matToMathlib A i j := by
  simp only [frob, matToMathlib, Matrix.of_apply, sum3_eq_finset_sum, toZ3_mul]

private lemma matrix_sum_apply {ι : Type*} (s : Finset ι)
    (M : ι → Matrix (Fin 3) (Fin 3) (ZMod 3)) (p q : Fin 3) :
    (∑ k ∈ s, M k) p q = ∑ k ∈ s, M k p q := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

private lemma evalScheme_eq_mathlib {r : Nat} (sch : BilinearScheme r) (A B : Mat3) :
    matToMathlib (evalScheme sch A B) =
      ∑ k : Fin r,
        ((∑ i : Fin 3, ∑ j : Fin 3, matToMathlib (sch.U k) i j * matToMathlib A i j) *
         (∑ i : Fin 3, ∑ j : Fin 3, matToMathlib (sch.V k) i j * matToMathlib B i j)) •
        matToMathlib (sch.W k) := by
  ext p q
  rw [matrix_sum_apply]
  simp only [matToMathlib, evalScheme, sumFinMat, mScale, Matrix.of_apply,
    Matrix.smul_apply, smul_eq_mul]
  rw [sumFin3_eq_finset_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [toZ3_mul, toZ3_mul, frob_eq_mathlib, frob_eq_mathlib]
  rfl

/-- Exact equivalence between `HasBilinearRankLe fullM3 r` and the standard Mathlib
bilinear rank definition over `Matrix (Fin 3) (Fin 3) (ZMod 3)`. -/
theorem hasBilinearRankLe_iff_textbook (r : Nat) :
    HasBilinearRankLe fullM3 r ↔
      ∃ (U V W : Fin r → Matrix (Fin 3) (Fin 3) (ZMod 3)),
        ∀ A B : Matrix (Fin 3) (Fin 3) (ZMod 3),
          (∑ k : Fin r,
            ((∑ i : Fin 3, ∑ j : Fin 3, U k i j * A i j) *
             (∑ i : Fin 3, ∑ j : Fin 3, V k i j * B i j)) • W k) = A * B := by
  constructor
  · rintro ⟨sch, hsch⟩
    refine ⟨fun k => matToMathlib (sch.U k), fun k => matToMathlib (sch.V k),
      fun k => matToMathlib (sch.W k), fun A B => ?_⟩
    have h := congrArg matToMathlib (hsch (matOfMathlib A) (matOfMathlib B) trivial)
    rw [evalScheme_eq_mathlib, matMul_eq_mathlib] at h
    exact h
  · rintro ⟨U, V, W, h⟩
    refine ⟨⟨fun k => matOfMathlib (U k), fun k => matOfMathlib (V k),
      fun k => matOfMathlib (W k)⟩, fun A B _ => ?_⟩
    have hEq := h (matToMathlib A) (matToMathlib B)
    have hLHS : matToMathlib (evalScheme
        ⟨fun k => matOfMathlib (U k), fun k => matOfMathlib (V k),
          fun k => matOfMathlib (W k)⟩ A B) = matToMathlib (matMul A B) := by
      rw [evalScheme_eq_mathlib, matMul_eq_mathlib]
      exact hEq
    funext i j
    exact congrArg (fun M => ofZ3 (M i j)) hLHS

/-- **Textbook Flagship Lower Bound (`R_{𝔽₃}(⟨3, 3, 3⟩) ≥ 20`):**
There is no rank-19 bilinear algorithm computing `3 × 3` matrix multiplication
`A * B` over `ZMod 3`. -/
theorem f3_matmul_3x3_bilinear_rank_ge_20_textbook :
    ¬ ∃ (U V W : Fin 19 → Matrix (Fin 3) (Fin 3) (ZMod 3)),
      ∀ A B : Matrix (Fin 3) (Fin 3) (ZMod 3),
        (∑ k : Fin 19,
          ((∑ i : Fin 3, ∑ j : Fin 3, U k i j * A i j) *
           (∑ i : Fin 3, ∑ j : Fin 3, V k i j * B i j)) • W k) = A * B :=
  fun h => f3_matmul3_rank_ge_20_ZERO_HYP ((hasBilinearRankLe_iff_textbook 19).mpr h)

/-- **Textbook Non-Vacuous Bracket (`20 ≤ R_{𝔽₃}(⟨3, 3, 3⟩) ≤ 23`):**
Simultaneously proves `R_{𝔽₃}(⟨3, 3, 3⟩) ≥ 20` and `R_{𝔽₃}(⟨3, 3, 3⟩) ≤ 23`
under the exact same standard Mathlib `Matrix (Fin 3) (Fin 3) (ZMod 3)` statement. -/
theorem f3_matmul_3x3_bilinear_rank_bracket_textbook :
    (¬ ∃ (U V W : Fin 19 → Matrix (Fin 3) (Fin 3) (ZMod 3)),
      ∀ A B : Matrix (Fin 3) (Fin 3) (ZMod 3),
        (∑ k : Fin 19,
          ((∑ i : Fin 3, ∑ j : Fin 3, U k i j * A i j) *
           (∑ i : Fin 3, ∑ j : Fin 3, V k i j * B i j)) • W k) = A * B) ∧
    (∃ (U V W : Fin 23 → Matrix (Fin 3) (Fin 3) (ZMod 3)),
      ∀ A B : Matrix (Fin 3) (Fin 3) (ZMod 3),
        (∑ k : Fin 23,
          ((∑ i : Fin 3, ∑ j : Fin 3, U k i j * A i j) *
           (∑ i : Fin 3, ∑ j : Fin 3, V k i j * B i j)) • W k) = A * B) :=
  ⟨f3_matmul_3x3_bilinear_rank_ge_20_textbook,
    (hasBilinearRankLe_iff_textbook 23).mp f3_matmul3_rank_bracket_ZERO_HYP.2⟩

end Nutz.F3_Rank333_TextbookBridge
